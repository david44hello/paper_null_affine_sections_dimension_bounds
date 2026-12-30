-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec4CommonScale

/-!
# Section 4: Iteration on restricted families and universal comparison `(4.3)` (`Sec4Iterate`)

Proves `sec4_universal_comparison` (`(4.3)`): given `sec4_common_scale_and_ordered_trace`,
runs the finite iteration on `y ∈ [0, β]` for `(4.5)` (`I(t) ≤ C w r^{-5ρ} F_y(t)`) using
`positive_cell_comparison`, cumulative earlier-mass cuts, mesh binning `(4.6)`, and
`hBand.even_mollifier_pairing`, then returns to the original masses once at `t = r` to derive a
contradiction for all sufficiently small dyadic `r`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

namespace Sec4ChartCtx

private def dy (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

private lemma dy_pos (j : ℕ) : 0 < dy j := by
  unfold dy
  positivity

private lemma dy_eq (j : ℕ) : dy j = ((2 : ℝ)⁻¹) ^ j := by
  rw [dy, zpow_neg, zpow_natCast, inv_pow]

private lemma dy_le_one (j : ℕ) : dy j ≤ 1 := by
  rw [dy_eq]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma dy_anti : Antitone dy := by
  intro i j hij
  rw [dy, dy, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

private lemma dy_add (i j : ℕ) : dy (i + j) = dy i * dy j := by
  simp only [dy_eq, pow_add]

private lemma dy_mul (i j : ℕ) : dy (i * j) = dy j ^ (i : ℝ) := by
  rw [dy_eq, dy_eq, Real.rpow_natCast, ← pow_mul, Nat.mul_comm]

private lemma dy_rpow (j : ℕ) (a : ℝ) :
    dy j ^ a = ((2 : ℝ)⁻¹) ^ ((j : ℝ) * a) := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), Real.rpow_natCast, dy_eq]

private lemma dy_rpow_geom (j : ℕ) (a : ℝ) :
    dy j ^ a = (((2 : ℝ)⁻¹) ^ a) ^ j := by
  rw [dy_rpow, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.rpow_natCast]

private lemma dy_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ dy j ^ a) := by
  simp_rw [dy_rpow_geom]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha)

private lemma dy_tendsto_zero : Tendsto dy atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  simpa only [← dy_eq] using h

private lemma dy_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j : ℕ ↦ dy j ^ a) atTop (𝓝 0) := by
  exact (dy_summable ha).tendsto_atTop_zero

private lemma eventually_large_inverse_power {a : ℝ} (ha : 0 < a)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C < dy n ^ (-a) := by
  filter_upwards [(dy_rpow_tendsto_zero ha).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))] with n hn
  have hd := dy_pos n
  change dy n ^ a < 1 / C at hn
  rw [Real.rpow_neg hd.le, ← one_div, lt_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact (lt_div_iff₀ hC).mp hn

private def envelope (β r t : ℝ) : ℝ := max (t ^ β) (r ^ β)

private lemma envelope_pos {β r t : ℝ} (ht : 0 < t) :
    0 < envelope β r t :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos ht β) (le_max_left _ _)

private lemma envelope_diag (β r : ℝ) : envelope β r r = r ^ β := by
  simp [envelope]

private lemma envelope_multiplier {β r t l : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hr : 0 < r) (ht : 0 < t) (hl : 0 < l) :
    min 1 ((t / l) ^ 2) * envelope β r l ≤ envelope β r t := by
  have ha : 0 ≤ min 1 ((t / l) ^ 2) := le_min zero_le_one (sq_nonneg _)
  have hb : min 1 ((t / l) ^ 2) ≤ 1 := min_le_left _ _
  have hc : min 1 ((t / l) ^ 2) * l ^ β ≤ t ^ β := by
    rcases le_total l t with hlt | htl
    · calc
        _ ≤ 1 * l ^ β := mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ t ^ β := by
          rw [one_mul]
          exact Real.rpow_le_rpow hl.le hlt hβ
    · have hdiv : t / l ≤ 1 := (div_le_one hl).mpr htl
      have hp : (t / l) ^ 2 ≤ (t / l) ^ β := by
        have h := Real.rpow_le_rpow_of_exponent_ge
          (show 0 < t / l by positivity) hdiv hβ2
        simpa using h
      calc
        _ ≤ (t / l) ^ β * l ^ β :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hp) (by positivity)
        _ = t ^ β := by
          rw [Real.div_rpow ht.le hl.le, div_mul_cancel₀ _ (by positivity)]
  unfold envelope
  rcases le_total (l ^ β) (r ^ β) with h | h
  · rw [max_eq_right h]
    exact (mul_le_of_le_one_left (by positivity) hb).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact hc.trans (le_max_left _ _)

private lemma beta_pos {m k : ℕ} (ctx : Sec4ChartCtx m k) : 0 < ctx.β := by
  have hq : 0 < ((⌊ctx.τ⌋₊ + 1 : ℕ) : ℝ) - ctx.τ := by
    apply sub_pos.mpr
    push_cast
    exact Nat.lt_floor_add_one _
  have hz : 0 ≤ max 0 (ctx.τ - ctx.θ) := le_max_left _ _
  exact lt_of_le_of_lt (by positivity) ctx.hβ_low

private lemma beta_lt_h {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    ctx.β < ctx.h :=
  lt_of_lt_of_le ctx.hβ_high (min_le_right _ _)

private lemma beta_lt_two {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    ctx.β < 2 :=
  lt_of_lt_of_le ctx.hβ_high (min_le_left _ _)

private lemma gamma_pos {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    0 < ctx.γ := by
  unfold γ
  linarith [ctx.hdplus]

private lemma trace_exponent_pos {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    0 < (ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ) := by
  linarith [ctx.hdplus]

private lemma exists_gain {m k : ℕ} (ctx : Sec4ChartCtx m k)
    {A : ℕ} (hA : 1 < A) (hAγ : 3 < (A : ℝ) * ctx.γ) :
    ∃ δ : ℝ, 0 < δ ∧ ctx.β + 2 * δ ≤ ctx.h ∧
      0 < ctx.γ - δ ∧ ctx.β ≤ (A : ℝ) * (ctx.γ - δ) := by
  have hAp : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hb := beta_lt_two ctx
  have h₁ : 0 < (ctx.h - ctx.β) / 2 := by linarith [beta_lt_h ctx]
  have h₂ : 0 < ctx.γ - ctx.β / (A : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hAp]
    linarith
  let δ := min ((ctx.h - ctx.β) / 2) (ctx.γ - ctx.β / (A : ℝ))
  have hd : 0 < δ := lt_min h₁ h₂
  have hdl : δ ≤ (ctx.h - ctx.β) / 2 := min_le_left _ _
  have hdr : δ ≤ ctx.γ - ctx.β / (A : ℝ) := min_le_right _ _
  have hdiv : ctx.β / (A : ℝ) ≤ ctx.γ - δ := by linarith
  refine ⟨δ, hd, by linarith, ?_, ?_⟩
  · exact lt_of_lt_of_le (div_pos (beta_pos ctx) hAp) hdiv
  · rw [mul_comm]
    exact (div_le_iff₀ hAp).mp hdiv

private def scaleCost {m k : ℕ} (ctx : Sec4ChartCtx m k) (n j : ℕ) : ℝ :=
  dy j ^ (ctx.s + (m : ℝ)) * envelope ctx.β (dy n) (dy j)

private lemma scaleCost_pos {m k : ℕ} (ctx : Sec4ChartCtx m k) (n j : ℕ) :
    0 < scaleCost ctx n j :=
  mul_pos (Real.rpow_pos_of_pos (dy_pos j) _) (envelope_pos (dy_pos j))

private lemma coarse_band_estimate {m k : ℕ} (ctx : Sec4ChartCtx m k)
    {δ H l r Q P : ℝ} (hδ : ctx.β + 2 * δ ≤ ctx.h)
    (hH : 0 ≤ H) (hl : 0 < l) (hl1 : l ≤ 1)
    (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hprod : Q * P ≤ H ^ 2 * (l ^ (ctx.s + (m : ℝ)) * envelope ctx.β r l)) :
    l ^ (-(m : ℝ) - ctx.θ / 2) * Real.sqrt (Q * P) ≤
      H * envelope ctx.β r l * l ^ δ := by
  have hF : 0 < envelope ctx.β r l := envelope_pos hl
  have hx : l ^ (ctx.h - 2 * δ) ≤ envelope ctx.β r l :=
    (Real.rpow_le_rpow_of_exponent_ge hl hl1
      (show ctx.β ≤ ctx.h - 2 * δ by linarith)).trans (le_max_left _ _)
  have hid (a b : ℝ) :
      (l ^ a) ^ 2 * l ^ b = l ^ (a + a + b) := by
    rw [sq, ← Real.rpow_add hl, ← Real.rpow_add hl]
  have heq :
      (l ^ (-(m : ℝ) - ctx.θ / 2)) ^ 2 * l ^ (ctx.s + (m : ℝ)) =
        (l ^ δ) ^ 2 * l ^ (ctx.h - 2 * δ) := by
    rw [hid, hid]
    congr 1
    unfold h
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ hP)]
  calc
    _ ≤ (l ^ (-(m : ℝ) - ctx.θ / 2)) ^ 2 *
        (H ^ 2 * (l ^ (ctx.s + (m : ℝ)) * envelope ctx.β r l)) :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = H ^ 2 * ((l ^ (-(m : ℝ) - ctx.θ / 2)) ^ 2 *
        l ^ (ctx.s + (m : ℝ))) * envelope ctx.β r l := by ring
    _ = H ^ 2 * ((l ^ δ) ^ 2 * l ^ (ctx.h - 2 * δ)) *
        envelope ctx.β r l := by rw [heq]
    _ ≤ H ^ 2 * ((l ^ δ) ^ 2 * envelope ctx.β r l) *
        envelope ctx.β r l := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (sq_nonneg _)) hF.le
    _ = (H * envelope ctx.β r l * l ^ δ) ^ 2 := by ring

private lemma fine_band_identity {m k : ℕ} (ctx : Sec4ChartCtx m k)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    l ^ (-(m : ℝ) - ctx.θ / 2) *
      Real.sqrt ((B * l ^ ctx.s) * (B * l ^ (ctx.s + (m : ℝ) - ctx.d_plus))) =
        B * l ^ ctx.γ := by
  have hid (a b c : ℝ) :
      (l ^ a) ^ 2 * (l ^ b * l ^ c) = l ^ (a + a + (b + c)) := by
    rw [sq, ← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
  have he :
      (l ^ (-(m : ℝ) - ctx.θ / 2)) ^ 2 *
        (l ^ ctx.s * l ^ (ctx.s + (m : ℝ) - ctx.d_plus)) =
          (l ^ ctx.γ) ^ 2 := by
    rw [hid, sq, ← Real.rpow_add hl]
    congr 1
    unfold γ
    ring
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
  calc
    _ = B ^ 2 * ((l ^ (-(m : ℝ) - ctx.θ / 2)) ^ 2 *
        (l ^ ctx.s * l ^ (ctx.s + (m : ℝ) - ctx.d_plus))) := by ring
    _ = _ := by rw [he]

private lemma fine_band_estimate {m k : ℕ} (ctx : Sec4ChartCtx m k)
    {A n j : ℕ} {δ : ℝ} (hj : A * n < j)
    (hg : 0 < ctx.γ - δ) (ha : ctx.β ≤ (A : ℝ) * (ctx.γ - δ)) :
    dy j ^ ctx.γ ≤ envelope ctx.β (dy n) (dy j) * dy j ^ δ := by
  have hjp := dy_pos j
  have hnp := dy_pos n
  have h₁ : dy j ^ (ctx.γ - δ) ≤ dy (A * n) ^ (ctx.γ - δ) :=
    Real.rpow_le_rpow hjp.le (dy_anti hj.le) hg.le
  have h₂ : dy (A * n) ^ (ctx.γ - δ) ≤ dy n ^ ctx.β := by
    rw [dy_mul, ← Real.rpow_mul hnp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hnp (dy_le_one n) ha
  calc
    _ = dy j ^ (ctx.γ - δ) * dy j ^ δ := by
      rw [← Real.rpow_add hjp, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((h₁.trans h₂).trans (le_max_right _ _)) (by positivity)

private def av {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i, f i

private lemma av_nonneg {N : ℕ} {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ av f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf i)

private lemma av_mono {N : ℕ} {f g : Fin N → ℝ} (hfg : ∀ i, f i ≤ g i) :
    av f ≤ av g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hfg i) (by positivity)

private lemma av_add {N : ℕ} (f g : Fin N → ℝ) :
    av (fun i ↦ f i + g i) = av f + av g := by
  rw [av, av, av, Finset.sum_add_distrib, mul_add]

private lemma av_mul {N : ℕ} (a : ℝ) (f : Fin N → ℝ) :
    av (fun i ↦ a * f i) = a * av f := by
  rw [av, av, ← Finset.mul_sum]
  ring

private lemma av_const {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    av (fun _ : Fin N ↦ a) = a := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [av, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma sqrt_product_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ a + b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg ha hb)).mp
  rw [Real.sq_sqrt (mul_nonneg ha hb)]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

private lemma av_pair_bound {N : ℕ} (hN : 1 ≤ N)
    (f g u : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ i, f i ≤ g i + D * Real.sqrt (B * av u * u i)) :
    av f ≤ av g + D * ((B + 1) * av u) := by
  have hw := av_nonneg hu
  calc
    av f ≤ av (fun i ↦ g i + D * (B * av u + u i)) := by
      apply av_mono
      intro i
      exact (hf i).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left
          (sqrt_product_le_add (mul_nonneg hB hw) (hu i)) hD) _)
    _ = av g + D * ((B + 1) * av u) := by
      rw [av_add, av_mul, av_add, av_const hN]
      ring

private lemma pair_series_bound
    {a b C W U β r t δ : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hr : 0 < r) (ht : 0 < t) (hd : 0 < δ)
    (g : ℕ → ℝ)
    (hg : ∀ j, g j ≤ U * envelope β r (dy j) * dy j ^ δ)
    (hpair : ENNReal.ofReal |a - b| ≤
      ∑' j : ℕ, ENNReal.ofReal
        (C * min 1 ((t / dy j) ^ 2) * W * g j)) :
    a ≤ b + (C * U * envelope β r t * (∑' j : ℕ, dy j ^ δ)) * W := by
  let K := C * U * envelope β r t * W
  have hFt := envelope_pos (β := β) (r := r) ht
  have hK : 0 ≤ K := by unfold K; positivity
  have hsum := dy_summable hd
  have hmajor : ∀ j : ℕ,
      C * min 1 ((t / dy j) ^ 2) * W * g j ≤ K * dy j ^ δ := by
    intro j
    have hl := dy_pos j
    have hm : 0 ≤ min 1 ((t / dy j) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hf := envelope_multiplier hβ hβ2 hr ht hl
    calc
      _ ≤ C * min 1 ((t / dy j) ^ 2) * W *
          (U * envelope β r (dy j) * dy j ^ δ) :=
        mul_le_mul_of_nonneg_left (hg j) (by positivity)
      _ = (C * U * W * dy j ^ δ) *
          (min 1 ((t / dy j) ^ 2) * envelope β r (dy j)) := by ring
      _ ≤ (C * U * W * dy j ^ δ) * envelope β r t :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = K * dy j ^ δ := by unfold K; ring
  have hn : ∀ j : ℕ, 0 ≤ K * dy j ^ δ :=
    fun j ↦ mul_nonneg hK (Real.rpow_nonneg (dy_pos j).le _)
  have he : ENNReal.ofReal |a - b| ≤
      ENNReal.ofReal (K * ∑' j : ℕ, dy j ^ δ) := by
    calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * dy j ^ δ) :=
        hpair.trans (ENNReal.tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hmajor j))
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hn (hsum.mul_left K), tsum_mul_left]
  have hs0 : 0 ≤ ∑' j : ℕ, dy j ^ δ :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (dy_pos j).le _
  have hab := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hs0)).mp he
  have hab' := (le_abs_self (a - b)).trans hab
  unfold K at hab'
  linarith

private abbrev Batch {m k : ℕ} (ctx : Sec4ChartCtx m k) (M N : ℕ) :=
  Fin N → ctx.FamilyWithBound M ctx.Z_borel

private abbrev Events (k m N : ℕ) :=
  {e : Fin N → Set (Mat k m × Z k m) // ∀ i, MeasurableSet (e i)}

private def Refines {k m N : ℕ} (e e₀ : Events k m N) : Prop :=
  ∀ i, e.1 i ⊆ e₀.1 i

private abbrev cutKernel {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :=
  restrictSpatialKernel (F i).σ (e.1 i) (e.2 i)

private abbrev outKernel {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :=
  pushPAKernel (cutKernel F e i)

private def spatialMass {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) : Measure (Z k m) :=
  (F i).ξ.bind (cutKernel F e i)

private def jointS {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    Measure (Mat k m × Z k m) :=
  jointSpatialMeasure (F i).ξ (cutKernel F e i)

private def jointO {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    Measure (Mat k m × E m) :=
  jointOutputMeasure (F i).ξ (outKernel F e i)

private def weightAt {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) : ℝ :=
  (jointS F e i univ).toReal

private def weight {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) : ℝ :=
  av (weightAt F e)

private def prior {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) : Measure (Z k m) :=
  ENNReal.ofReal (1 / (N : ℝ)) •
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), spatialMass F e j

private def traceAt {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) : ℝ :=
  ∫ p, ctx.hTr.trace (prior F e i) (F i).ξ (outKernel F e i) p ∂(jointO F e i)

private def mollAt {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (ψ : E m → ℝ)
    (j : ℕ) (i : Fin N) : ℝ :=
  ∫ p, mollifyProj ψ (dy j) (prior F e i) p.1 p.2 ∂(jointO F e i)

private def cellAt {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (j : ℕ) (i : Fin N) : ℝ :=
  (∫⁻ p, prior F e i (spatialCube j (spatialCell j p.2)) *
    outKernel F e i p.1 (outputCube j (outputCell j (PA p.1 p.2)))
      ∂(jointS F e i)).toReal

private def cellAv {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (j : ℕ) : ℝ :=
  av (cellAt F e j)

private def Fits {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (j : ℕ) (Q P : ℝ) : Prop :=
  0 ≤ Q ∧ 0 ≤ P ∧
    (∀ i x, prior F e i (Metric.closedBall x (dy j)) ≤ ENNReal.ofReal Q) ∧
    (∀ i, ∀ᵐ A ∂(F i).ξ, ∀ u,
      outKernel F e i A (Metric.closedBall u (dy j)) ≤ ENNReal.ofReal P)

private lemma weightAt_nonneg {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    0 ≤ weightAt F e i :=
  ENNReal.toReal_nonneg

private lemma weight_nonneg {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) :
    0 ≤ weight F e :=
  av_nonneg (weightAt_nonneg F e)

private lemma jointS_le {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    jointS F e i ≤ jointSpatialMeasure (F i).ξ (F i).σ := by
  unfold jointS cutKernel
  rw [jointSpatialMeasure_restrictSpatialKernel]
  exact Measure.restrict_le_self

private lemma jointS_fin {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    jointS F e i univ < ⊤ :=
  lt_of_le_of_lt ((jointS_le F e i univ).trans (F i).hΓ_mass) ENNReal.ofReal_lt_top

private lemma jointO_univ {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    jointO F e i univ = jointS F e i univ := by
  have hm : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  unfold jointO outKernel jointS
  rw [jointOutputMeasure_eq_map_jointSpatialMeasure, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ]

private lemma jointO_bound {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    jointO F e i univ ≤ ENNReal.ofReal (weightAt F e i) := by
  rw [jointO_univ, weightAt, ENNReal.ofReal_toReal (jointS_fin F e i).ne]

private lemma spatialMass_univ {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    spatialMass F e i univ = jointS F e i univ := by
  unfold spatialMass jointS
  rw [Measure.bind_apply MeasurableSet.univ (cutKernel F e i).measurable.aemeasurable,
    jointSpatialMeasure_apply _ _ MeasurableSet.univ]
  simp only [preimage_univ]

private lemma spatialMass_le {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    spatialMass F e i ≤ (F i).ξ.bind (F i).σ :=
  bind_restrictSpatialKernel_le _ _ _ _

private lemma outKernel_le {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) (A : Mat k m) :
    outKernel F e i A ≤ pushPAKernel (F i).σ A :=
  pushPAKernel_restrictSpatialKernel_le _ _ _ _

private lemma measure_sum_apply_aux {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) (U : Set X) :
    (∑ i ∈ s, μ i) U = ∑ i ∈ s, μ i U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_apply, ih]

private lemma prior_bound {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N)
    (U : Set (Z k m)) (b : Fin N → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hμ : ∀ j, spatialMass F e j U ≤ ENNReal.ofReal (b j)) :
    prior F e i U ≤ ENNReal.ofReal (av b) := by
  unfold prior av
  rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, measure_sum_apply_aux,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hb j)]
  gcongr
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val),
        ENNReal.ofReal (b j) := Finset.sum_le_sum fun j _ ↦ hμ j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ bot_le)

private lemma prior_univ {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    prior F e i univ ≤ ENNReal.ofReal (weight F e) := by
  apply prior_bound F e i univ (weightAt F e) (weightAt_nonneg F e)
  intro j
  rw [spatialMass_univ, weightAt, ENNReal.ofReal_toReal (jointS_fin F e j).ne]

private lemma prior_finite {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    IsFiniteMeasure (prior F e i) :=
  ⟨lt_of_le_of_lt (prior_univ F e i) ENNReal.ofReal_lt_top⟩

private lemma prior_ball {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (hN : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    AllScaleBallBound (prior F e i) ctx.s (M : ℝ) := by
  intro t ht ht1 x
  have h := prior_bound F e i (Metric.closedBall x t)
    (fun _ ↦ (M : ℝ) * t ^ ctx.s) (fun _ ↦ by positivity)
    (fun j ↦ (spatialMass_le F e j _).trans ((F j).hμ_ball t ht ht1 x))
  rwa [av_const hN] at h

private lemma prior_support {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (hN : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N) (i : Fin N)
    {R : ℝ} (hR : ctx.K'' ⊆ Metric.closedBall 0 R) :
    prior F e i (Metric.closedBall 0 R)ᶜ = 0 := by
  have hz : ∀ j, spatialMass F e j (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal 0 := by
    intro j
    rw [ENNReal.ofReal_zero]
    apply (spatialMass_le F e j _).trans
    rw [Measure.bind_apply measurableSet_closedBall.compl (F j).σ.measurable.aemeasurable]
    have hzero : (fun A ↦ (F j).σ A (Metric.closedBall 0 R)ᶜ) =ᵐ[(F j).ξ] 0 := by
      filter_upwards [(F j).hσ_supp] with A hA
      exact measure_mono_null (compl_subset_compl.mpr hR) hA.1
    rw [lintegral_congr_ae hzero]
    simp
  have h := prior_bound F e i (Metric.closedBall 0 R)ᶜ
    (fun _ ↦ 0) (fun _ ↦ le_rfl) hz
  rw [av_const hN, ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.mp h

private lemma output_bounds {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N)
    {R : ℝ} (hR : ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
      PA A x ∈ Metric.closedBall 0 R) :
    ∀ᵐ A ∂(F i).ξ,
      outKernel F e i A (Metric.closedBall 0 R)ᶜ = 0 ∧
      outKernel F e i A univ ≤ ENNReal.ofReal (M : ℝ) ∧
      AllScaleBallBound (outKernel F e i A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ) := by
  have hs : ∀ᵐ A ∂(F i).ξ, A ∈ matBox k m ctx.B_chart := by
    rw [ae_iff]
    exact (F i).hξ_supp
  filter_upwards [hs, (F i).hσ_supp, (F i).hν_ball] with A hA hσ hν
  have hm : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hle := outKernel_le F e i A
  refine ⟨?_, ?_, AllScaleBallBound.of_le hle hν⟩
  · apply nonpos_iff_eq_zero.mp
    apply (hle _).trans
    change ((F i).σ A).map (PA A) (Metric.closedBall 0 R)ᶜ ≤ 0
    rw [Measure.map_apply hm measurableSet_closedBall.compl]
    apply le_of_eq
    apply measure_mono_null _ hσ.1
    intro x hx hxK
    exact hx (hR A hA x hxK)
  · apply (hle _).trans
    change ((F i).σ A).map (PA A) univ ≤ _
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact hσ.2.1

private lemma default_fits {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (hN : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N) (j : ℕ) :
    Fits F e j ((M : ℝ) * dy j ^ ctx.s)
      ((M : ℝ) * dy j ^ (ctx.s + (m : ℝ) - ctx.d_plus)) := by
  have hd := dy_pos j
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro i x
    exact prior_ball hN F e i _ hd (dy_le_one j) x
  · intro i
    filter_upwards [(F i).hν_ball] with A hA
    exact AllScaleBallBound.of_le (outKernel_le F e i A) hA _ hd (dy_le_one j)

private lemma fits_mono_depth {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    {F : Batch ctx M N} {e : Events k m N} {d j : ℕ} {Q P : ℝ}
    (hf : Fits F e d Q P) (hdj : d ≤ j) : Fits F e j Q P := by
  refine ⟨hf.1, hf.2.1, ?_, ?_⟩
  · intro i x
    exact (measure_mono (Metric.closedBall_subset_closedBall (dy_anti hdj))).trans
      (hf.2.2.1 i x)
  · intro i
    filter_upwards [hf.2.2.2 i] with A hA
    intro u
    exact (measure_mono (Metric.closedBall_subset_closedBall (dy_anti hdj))).trans (hA u)

private lemma chart_radii {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    ∃ R_s R_o : ℝ, 0 < R_s ∧ 0 < R_o ∧
      ctx.K'' ⊆ Metric.closedBall 0 R_s ∧
      ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
        PA A x ∈ Metric.closedBall 0 R_o := by
  obtain ⟨S, hS⟩ := ctx.hK'.isBounded.subset_closedBall (0 : Z k m)
  let D : Set (Fin m → Fin k → ℝ) :=
    Set.pi univ (fun _ ↦ Set.pi univ
      (fun _ ↦ Set.Icc (-ctx.B_chart) ctx.B_chart))
  have hD : IsCompact D := by
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let f : (Fin m → Fin k → ℝ) → Mat k m := fun a ↦ Matrix.of a
  have hf : Continuous f := by
    exact continuous_id
  have hbox : matBox k m ctx.B_chart ⊆ f '' D := by
    intro A hA
    refine ⟨fun i j ↦ A i j, ?_, rfl⟩
    intro i _ j _
    exact abs_le.mp (hA i j)
  have hC := ((hD.image hf).prod ctx.hK').image
    (continuous_PA (k := k) (m := m))
  obtain ⟨T, hT⟩ := hC.isBounded.subset_closedBall (0 : E m)
  refine ⟨max S 1, max T 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_⟩
  · intro x hx
    exact Metric.closedBall_subset_closedBall (le_max_left S 1) (hS hx.1)
  · intro A hA x hx
    apply Metric.closedBall_subset_closedBall (le_max_left T 1)
    exact hT ⟨(A, x), ⟨hbox hA, hx.1⟩, rfl⟩

private lemma mollify_nonneg {k m : ℕ} {ψ : E m → ℝ}
    (hψ : SmoothProbDensity m ψ) {t : ℝ} (ht : 0 < t)
    (μ : Measure (Z k m)) (A : Mat k m) (u : E m) :
    0 ≤ mollifyProj ψ t μ A u := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (hψ.2.2.1 _)

private lemma mollify_integrable {k m : ℕ} {ψ : E m → ℝ}
    (hψ : SmoothProbDensity m ψ) {t : ℝ} (ht : 0 < t)
    (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (Λ : Measure (Mat k m × E m)) [IsFiniteMeasure Λ] :
    Integrable (fun p : Mat k m × E m ↦ mollifyProj ψ t μ p.1 p.2) Λ := by
  have hc : IsCompact (tsupport ψ) := hψ.2.1
  obtain ⟨B, hB⟩ := (hc.image hψ.1.continuous).bddAbove
  have hbound : ∀ v, ψ v ≤ max B 0 := by
    intro v
    by_cases hv : ψ v = 0
    · rw [hv]
      exact le_max_right _ _
    · exact (hB ⟨v, subset_closure (show v ∈ Function.support ψ from hv), rfl⟩).trans
        (le_max_left _ _)
  let D := t ^ (-(m : ℝ)) * max B 0
  have hmeas : Measurable (fun p : (Mat k m × E m) × Z k m ↦
      dilate m ψ t (p.1.2 - PA p.1.1 p.2)) := by
    have hp : Continuous (fun p : (Mat k m × E m) × Z k m ↦ PA p.1.1 p.2) :=
      continuous_PA.comp ((continuous_fst.fst).prodMk continuous_snd)
    exact (continuous_const.mul (hψ.1.continuous.comp
      ((continuous_fst.snd.sub hp).const_smul (t⁻¹ : ℝ)))).measurable
  have hm : Measurable (fun p : Mat k m × E m ↦ mollifyProj ψ t μ p.1 p.2) := by
    unfold mollifyProj
    exact (hmeas.stronglyMeasurable.integral_prod_right').measurable
  apply (integrable_const (μ := Λ) (∫ _ : Z k m, D ∂μ)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (mollify_nonneg hψ ht μ _ _)]
  unfold mollifyProj
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) (hψ.2.2.1 _)
  · exact integrable_const _
  · exact Eventually.of_forall fun x ↦
      mul_le_mul_of_nonneg_left (hbound _) (Real.rpow_nonneg ht.le _)

private lemma cell_comparison_average {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ (ψ : E m → ℝ) (C : ℝ), SmoothProbDensity m ψ ∧
      (∀ v, ψ (-v) = ψ v) ∧ 0 < C ∧
      ∀ (N : ℕ) (F : Batch ctx M N) (e : Events k m N) (j : ℕ),
        cellAv F e j ≤ C * dy j ^ (ctx.s + (m : ℝ)) * av (mollAt F e ψ j) := by
  obtain ⟨ψ, C, hψ, heven, hC, hcmp⟩ :=
    positive_cell_comparison (k := k) (m := m) ctx.hB_chart
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨ψ, C * M, hψ, heven, mul_pos hC hMp, ?_⟩
  intro N F e j
  have ht := dy_pos j
  unfold cellAv
  rw [← av_mul]
  apply av_mono
  intro i
  have hμ : IsFiniteMeasure (prior F e i) := prior_finite F e i
  have hξ : IsFiniteMeasure (F i).ξ :=
    ⟨lt_of_le_of_lt (F i).hξ_mass ENNReal.ofReal_lt_top⟩
  have hΛ : IsFiniteMeasure (jointO F e i) :=
    ⟨lt_of_le_of_lt (jointO_bound F e i) ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ A ∂(F i).ξ,
      IsFiniteMeasure (cutKernel F e i A) ∧
        BallBoundAt (cutKernel F e i A) ctx.s (M : ℝ) (dy j) := by
    filter_upwards [(F i).hσ_supp] with A hA
    have hle : cutKernel F e i A ≤ (F i).σ A := Measure.restrict_le_self
    refine ⟨⟨lt_of_le_of_lt ((hle univ).trans hA.2.1) ENNReal.ofReal_lt_top⟩,
      BallBoundAt.of_le hle (hA.2.2 _ ht (dy_le_one j))⟩
  have hc := hcmp j (prior F e i) (F i).ξ (cutKernel F e i)
    ctx.s M hMp.le hμ hξ (F i).hξ_supp hσ
  have hint := mollify_integrable hψ ht (prior F e i) (jointO F e i)
  have hnn : 0 ≤ᵐ[jointO F e i]
      (fun p : Mat k m × E m ↦ mollifyProj ψ (dy j) (prior F e i) p.1 p.2) :=
    Eventually.of_forall fun p ↦ mollify_nonneg hψ ht _ _ _
  have heq :
      (∫⁻ p, ENNReal.ofReal (mollifyProj ψ (dy j) (prior F e i) p.1 p.2)
        ∂(jointO F e i)) = ENNReal.ofReal (mollAt F e ψ j i) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have hreal : 0 ≤ mollAt F e ψ j i := integral_nonneg_of_ae hnn
  change (∫⁻ p, prior F e i (spatialCube j (spatialCell j p.2)) *
      outKernel F e i p.1 (outputCube j (outputCell j (PA p.1 p.2)))
        ∂(jointS F e i)) ≤
    ENNReal.ofReal (C * (M : ℝ) * dy j ^ (ctx.s + (m : ℝ))) *
      ∫⁻ p, ENNReal.ofReal (mollifyProj ψ (dy j) (prior F e i) p.1 p.2)
        ∂(jointO F e i) at hc
  rw [heq, ← ENNReal.ofReal_mul (by positivity)] at hc
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h

private lemma trace_series_ae {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (hN : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N)
    {R_s R_o : ℝ} (hs : 0 < R_s) (ho : 0 < R_o)
    (hKs : ctx.K'' ⊆ Metric.closedBall 0 R_s)
    (hKo : ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
      PA A x ∈ Metric.closedBall 0 R_o)
    (i : Fin N) :
    ∀ᵐ p ∂(jointO F e i),
      HasSum (fun j ↦ dyadicBand ctx.part j (prior F e i) (fun _ ↦ 1) p)
        (ctx.hTr.trace (prior F e i) (F i).ξ (outKernel F e i) p) := by
  obtain ⟨C, hC, htr⟩ :=
    ctx.hTr.trace_l2_and_weighted ctx.B_chart R_s R_o ctx.hB_chart hs ho
      ctx.θ ctx.s (ctx.s + (m : ℝ) - ctx.d_plus) ctx.hθ0 ctx.hθk
      (trace_exponent_pos ctx)
  have hM : 0 ≤ (M : ℝ) := by positivity
  have h := htr (prior F e i) (F i).ξ (outKernel F e i)
    (weight F e) M M M M M
    (weight_nonneg F e) hM hM hM hM hM
    (prior_support hN F e i hKs) (prior_univ F e i) (prior_ball hN F e i)
    (F i).hξ_supp (F i).hξ_mass (F i).hξ_ball (output_bounds F e i hKo)
  filter_upwards [h.2.2] with p hp
  exact hp.1

private lemma all_band_bounds {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    {A n : ℕ} (hN : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N)
    {δ H : ℝ} (hd : ctx.β + 2 * δ ≤ ctx.h)
    (hg : 0 < ctx.γ - δ) (ha : ctx.β ≤ (A : ℝ) * (ctx.γ - δ))
    (hH : 1 ≤ H)
    (hcoarse : ∀ j ≤ A * n, ∃ Q P : ℝ, Fits F e j Q P ∧
      Q * P ≤ H ^ 2 * scaleCost ctx n j) :
    ∃ Q P : ℕ → ℝ, ∀ j, Fits F e j (Q j) (P j) ∧
      dy j ^ (-(m : ℝ) - ctx.θ / 2) * Real.sqrt (Q j * P j) ≤
        (((M : ℝ) + 1) * H) * envelope ctx.β (dy n) (dy j) * dy j ^ δ := by
  have hH0 : 0 ≤ H := by linarith
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hall : ∀ j, ∃ Q P : ℝ, Fits F e j Q P ∧
      dy j ^ (-(m : ℝ) - ctx.θ / 2) * Real.sqrt (Q * P) ≤
        (((M : ℝ) + 1) * H) * envelope ctx.β (dy n) (dy j) * dy j ^ δ := by
    intro j
    have hl := dy_pos j
    have hf := envelope_pos (β := ctx.β) (r := dy n) hl
    by_cases hj : j ≤ A * n
    · obtain ⟨Q, P, hfit, hp⟩ := hcoarse j hj
      refine ⟨Q, P, hfit, ?_⟩
      have he := coarse_band_estimate ctx (r := dy n) hd hH0 hl (dy_le_one j)
        hfit.1 hfit.2.1 hp
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hf.le
      nlinarith [mul_nonneg hM hH0]
    · refine ⟨_, _, default_fits hN F e j, ?_⟩
      rw [fine_band_identity ctx hl hM]
      have he := fine_band_estimate ctx (lt_of_not_ge hj) hg ha
      have hMH : (M : ℝ) ≤ ((M : ℝ) + 1) * H := by
        nlinarith [mul_nonneg hM (sub_nonneg.mpr hH)]
      calc
        _ ≤ (M : ℝ) * (envelope ctx.β (dy n) (dy j) * dy j ^ δ) :=
          mul_le_mul_of_nonneg_left he hM
        _ ≤ (((M : ℝ) + 1) * H) *
            (envelope ctx.β (dy n) (dy j) * dy j ^ δ) :=
          mul_le_mul_of_nonneg_right hMH (by positivity)
        _ = _ := by ring
  choose Q P h using hall
  exact ⟨Q, P, h⟩

private lemma ordered_trace_absorb {β v r w : ℝ}
    (hr : 0 < r) (hw : r ^ (v + 1) ≤ w) :
    r ^ β * w + r ^ (β + v + 1) ≤ 2 * w * r ^ β := by
  rw [show β + v + 1 = β + (v + 1) by ring, Real.rpow_add hr]
  have h := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hr.le β)
  linarith

private lemma analytic_estimate {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) {A : ℕ} (hA : 1 < A)
    (hAγ : 3 < (A : ℝ) * ctx.γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n N : ℕ) (_ : 1 ≤ N) (F : Batch ctx M N) (e : Events k m N)
        (H : ℝ), 1 ≤ H →
        dy n ^ (ctx.v + 1) ≤ weight F e →
        av (traceAt F e) ≤ dy n ^ ctx.β * weight F e + dy n ^ (ctx.β + ctx.v + 1) →
        (∀ j ≤ A * n, ∃ Q P : ℝ, Fits F e j Q P ∧
          Q * P ≤ H ^ 2 * scaleCost ctx n j) →
        ∀ j, cellAv F e j ≤ C * H * (weight F e * scaleCost ctx n j) := by
  obtain ⟨δ, hδ, hd, hg, ha⟩ := exists_gain ctx hA hAγ
  obtain ⟨Rs, Ro, hs, ho, hKs, hKo⟩ := chart_radii ctx
  obtain ⟨ψ, C₀, hψ, heven, hC₀, hcmp⟩ := cell_comparison_average ctx M hM
  obtain ⟨C₁, hC₁, hpair⟩ :=
    ctx.hBand.even_mollifier_pairing ctx.B_chart Rs Ro ctx.hB_chart hs ho
      ψ hψ heven ctx.θ ctx.hθ0 ctx.hθk
  let S : ℝ := ∑' j : ℕ, dy j ^ δ
  have hS : 0 ≤ S := tsum_nonneg fun j ↦ Real.rpow_nonneg (dy_pos j).le _
  let B := (M : ℝ) + 1
  have hB : 0 < B := by unfold B; positivity
  let C := C₀ * (2 + C₁ * B * S * B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro n N hN F e H hH hw htrace hcoarse
  obtain ⟨Q, P, hQP⟩ := all_band_bounds hN F e hd hg ha hH hcoarse
  have hr := dy_pos n
  have hw0 := weight_nonneg F e
  have hH0 : 0 < H := by linarith
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  intro jt
  have ht := dy_pos jt
  let G := envelope ctx.β (dy n) (dy jt)
  have hG : 0 < G := envelope_pos ht
  let D := C₁ * (B * H) * G * S
  have hD : 0 ≤ D := by unfold D; positivity
  have hpoint : ∀ i, mollAt F e ψ jt i ≤ traceAt F e i +
      D * Real.sqrt ((M : ℝ) * av (weightAt F e) * weightAt F e i) := by
    intro i
    have hi := weightAt_nonneg F e i
    have hout := output_bounds F e i hKo
    have hall : ∀ᵐ A ∂(F i).ξ, ∀ j u,
        outKernel F e i A (Metric.closedBall u (dy j)) ≤ ENNReal.ofReal (P j) := by
      exact ae_all_iff.mpr fun j ↦ (hQP j).1.2.2.2 i
    have hν : ∀ᵐ A ∂(F i).ξ, outKernel F e i A (Metric.closedBall 0 Ro)ᶜ = 0 ∧
        ∀ j u, outKernel F e i A (Metric.closedBall u (dy j)) ≤ ENNReal.ofReal (P j) := by
      filter_upwards [hout, hall] with A hA hA'
      exact ⟨hA.1, hA'⟩
    have hp := hpair (prior F e i) (F i).ξ (outKernel F e i)
      (weight F e) (weightAt F e i) M Q P
      (ctx.hTr.trace (prior F e i) (F i).ξ (outKernel F e i))
      hw0 hi hM0 (fun j ↦ ⟨(hQP j).1.1, (hQP j).1.2.1⟩)
      (prior_support hN F e i hKs) (prior_univ F e i)
      (fun j x ↦ (hQP j).1.2.2.1 i x)
      (F i).hξ_supp (F i).hξ_ball (jointO_bound F e i) hν jt
    have herr := hp.2 (trace_series_ae hN F e hs ho hKs hKo i)
    have herr' :
        ENNReal.ofReal |mollAt F e ψ jt i - traceAt F e i| ≤
        ∑' j : ℕ, ENNReal.ofReal
          (C₁ * min 1 ((dy jt / dy j) ^ 2) *
            Real.sqrt ((M : ℝ) * weight F e * weightAt F e i) *
            (dy j ^ (-(m : ℝ) - ctx.θ / 2) * Real.sqrt (Q j * P j))) := by
      simpa only [mollAt, traceAt, jointO, dy, mul_assoc] using herr
    exact pair_series_bound hC₁.le (Real.sqrt_nonneg _) (mul_pos hB hH0).le
      (beta_pos ctx).le (beta_lt_two ctx).le hr ht hδ
      (fun j ↦ dy j ^ (-(m : ℝ) - ctx.θ / 2) * Real.sqrt (Q j * P j))
      (fun j ↦ (hQP j).2) herr'
  have hav := av_pair_bound hN (mollAt F e ψ jt) (traceAt F e) (weightAt F e)
    (weightAt_nonneg F e) hM0 hD hpoint
  have ht' : av (traceAt F e) ≤ 2 * weight F e * G := by
    apply htrace.trans
    apply (ordered_trace_absorb (β := ctx.β) hr hw).trans
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hma : av (mollAt F e ψ jt) ≤
      (2 + C₁ * B * S * B) * H * (weight F e * G) := by
    calc
      _ ≤ av (traceAt F e) + D * (B * weight F e) := hav
      _ ≤ 2 * weight F e * G + D * (B * weight F e) := add_le_add_left ht' _
      _ ≤ 2 * weight F e * G * H + D * (B * weight F e) := by
        exact add_le_add_left (le_mul_of_one_le_right (by positivity) hH) _
      _ = _ := by unfold D; ring
  calc
    cellAv F e jt ≤ C₀ * dy jt ^ (ctx.s + (m : ℝ)) * av (mollAt F e ψ jt) :=
      hcmp N F e jt
    _ ≤ C₀ * dy jt ^ (ctx.s + (m : ℝ)) *
        ((2 + C₁ * B * S * B) * H * (weight F e * G)) :=
      mul_le_mul_of_nonneg_left hma (by positivity)
    _ = C * H * (weight F e * scaleCost ctx n jt) := by
      unfold C scaleCost G
      ring

private lemma coarse_cost_comparison {m k : ℕ} (ctx : Sec4ChartCtx m k)
    {n d j : ℕ} {ρ : ℝ} (hdj : d ≤ j)
    (hgap : ((j - d : ℕ) : ℝ) * (ctx.s + (m : ℝ) + ctx.β) ≤ (n : ℝ) * ρ) :
    scaleCost ctx n d ≤ dy n ^ (-ρ) * scaleCost ctx n j := by
  let l := dy (j - d)
  have hl : 0 < l := dy_pos _
  have hl1 : l ≤ 1 := dy_le_one _
  have hr := dy_pos n
  have ht := dy_pos d
  have he : dy j = dy d * l := by
    unfold l
    rw [← dy_add, Nat.add_sub_of_le hdj]
  have hsmall : dy n ^ ρ ≤ l ^ (ctx.s + (m : ℝ) + ctx.β) := by
    unfold l
    rw [dy_rpow, dy_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hgap
  have hβ := beta_pos ctx
  have hβl : l ^ ctx.β ≤ 1 :=
    Real.rpow_le_one hl.le hl1 hβ.le
  have hF : envelope ctx.β (dy n) (dy d) * l ^ ctx.β ≤
      envelope ctx.β (dy n) (dy j) := by
    unfold envelope
    rw [he, Real.mul_rpow ht.le hl.le]
    rcases le_total (dy d ^ ctx.β) (dy n ^ ctx.β) with h | h
    · rw [max_eq_right h]
      exact (mul_le_of_le_one_right (by positivity) hβl).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact le_max_left _ _
  have hstep : dy n ^ ρ * scaleCost ctx n d ≤ scaleCost ctx n j := by
    calc
      _ ≤ l ^ (ctx.s + (m : ℝ) + ctx.β) * scaleCost ctx n d :=
        mul_le_mul_of_nonneg_right hsmall (scaleCost_pos ctx n d).le
      _ = (dy d * l) ^ (ctx.s + (m : ℝ)) *
          (envelope ctx.β (dy n) (dy d) * l ^ ctx.β) := by
        unfold scaleCost
        rw [Real.rpow_add hl, Real.mul_rpow ht.le hl.le]
        ring
      _ ≤ (dy d * l) ^ (ctx.s + (m : ℝ)) * envelope ctx.β (dy n) (dy j) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
      _ = scaleCost ctx n j := by rw [← he]; rfl
  rw [Real.rpow_neg hr.le, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

private lemma exists_mesh {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (A : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ D : Finset ℕ,
      D.card ≤ K ∧ (∀ d ∈ D, d ≤ A * n) ∧
      ∀ j ≤ A * n, ∃ d ∈ D, d ≤ j ∧
        scaleCost ctx n d ≤ dy n ^ (-ρ) * scaleCost ctx n j := by
  obtain ⟨b, hb⟩ := exists_nat_gt ((ctx.s + (m : ℝ) + ctx.β) / ρ)
  have hs := ctx.hs0
  have hβ := beta_pos ctx
  have hbp : 0 < (b : ℝ) :=
    lt_trans (by positivity) hb
  have hb0 : 0 < b := by exact_mod_cast hbp
  have hb' : ctx.s + (m : ℝ) + ctx.β ≤ (b : ℝ) * ρ :=
    ((div_lt_iff₀ hρ).mp hb).le
  refine ⟨A * (2 * b) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop b] with n hn
  let L := n / b
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hb0).mpr (by simpa using hn)
  have hLn : L * b ≤ n := Nat.div_mul_le_self n b
  have hnl : n < (L + 1) * b := by
    have hrem := Nat.mod_lt n hb0
    have hdiv := Nat.mod_add_div n b
    unfold L
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / b) b]
    omega
  have hn' : n ≤ 2 * b * L := by
    calc
      n ≤ (L + 1) * b := hnl.le
      _ ≤ (2 * L) * b := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let D := (Finset.range (A * (2 * b) + 1)).image (fun i ↦ i * L)
  refine ⟨D.filter (fun d ↦ d ≤ A * n), ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans
      ((Finset.card_image_le).trans (by rw [Finset.card_range]))
  · intro d hd
    exact (Finset.mem_filter.mp hd).2
  · intro j hj
    let d := j / L * L
    have hLp : 0 < L := hL
    have hdj : d ≤ j := Nat.div_mul_le_self j L
    have hquot : j / L ≤ A * (2 * b) := by
      have hle : j ≤ A * (2 * b) * L := by
        calc
          _ ≤ A * n := hj
          _ ≤ A * (2 * b * L) := Nat.mul_le_mul_left _ hn'
          _ = _ := by ring
      have hmul := (Nat.div_mul_le_self j L).trans hle
      exact Nat.le_of_mul_le_mul_right hmul hLp
    have hmem : d ∈ D := by
      exact Finset.mem_image.mpr
        ⟨j / L, Finset.mem_range.mpr (by omega), rfl⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨hmem, hdj.trans hj⟩, hdj,
      coarse_cost_comparison ctx hdj ?_⟩
    have hdiff : j - d ≤ L := by
      have hm := Nat.mod_lt j hLp
      have he := Nat.mod_add_div j L
      unfold d
      rw [Nat.mul_comm (j / L) L]
      omega
    have hdiff' : ((j - d : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiff
    have hLn' : (L : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
    calc
      _ ≤ (L : ℝ) * (ctx.s + (m : ℝ) + ctx.β) :=
        mul_le_mul_of_nonneg_right hdiff' (by positivity)
      _ ≤ (L : ℝ) * ((b : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ((L : ℝ) * (b : ℝ)) * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLn' hρ.le

private lemma prefix_mass_cut {N : ℕ} (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hinc : ∀ i, a i ≤ B) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j) < T), a i
        ≤ T + B := by
  classical
  let s := Finset.univ.filter (fun i : Fin N ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j) < T)
  change ∑ i ∈ s, a i ≤ T + B
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    have hi : i ∈ s := Finset.max'_mem _ _
    have hit := (Finset.mem_filter.mp hi).2
    let p := Finset.univ.filter (fun j : Fin N ↦ j.val < i.val)
    have hip : i ∉ p := by simp [p]
    have hsub : s ⊆ insert i p := by
      intro j hj
      have hji : j ≤ i := Finset.le_max' _ j hj
      by_cases he : j = i
      · exact Finset.mem_insert.mpr (Or.inl he)
      · have hlt : j < i := lt_of_le_of_ne hji he
        exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    calc
      _ ≤ ∑ j ∈ insert i p, a j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ ha j)
      _ = a i + ∑ j ∈ p, a j := Finset.sum_insert hip
      _ ≤ B + T := add_le_add (hinc i) hit.le
      _ = T + B := add_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact add_nonneg hT hB

private lemma prefix_average_cut {N : ℕ} (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hinc : ∀ i, a i ≤ B) :
    (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
      (1 / (N : ℝ)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j) < T), a i
        ≤ T + (1 / (N : ℝ)) * B := by
  have hc : 0 ≤ 1 / (N : ℝ) := by positivity
  have h := prefix_mass_cut (fun i ↦ (1 / (N : ℝ)) * a i)
    (fun i ↦ mul_nonneg hc (ha i)) hT (mul_nonneg hc hB)
    (fun i ↦ mul_le_mul_of_nonneg_left (hinc i) hc)
  simp only [← Finset.mul_sum] at h
  exact h

private lemma spatialCube_subset_balls {k m : ℕ} (d : ℕ)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    let L : ℕ := k + m + 1
    let c : ((Fin k → Fin L) × (Fin m → Fin L)) → Z k m := fun idx ↦
      (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + ((idx.1 i : ℝ) + 1 / 2) / (L : ℝ)) * dy d,
       WithLp.toLp 2 fun j ↦ ((q.2 j : ℝ) + ((idx.2 j : ℝ) + 1 / 2) / (L : ℝ)) * dy d)
    spatialCube d q ⊆ ⋃ idx, Metric.closedBall (c idx) (dy d) := by
  intro L c x hx
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdy : dy d = ((2 : ℝ) ^ d)⁻¹ := by rw [dy, zpow_neg, zpow_natCast]
  have hcoord : ∀ {n : ℕ} (hn : n ≤ k + m) (u : E n) (r : Fin n → ℤ),
      (∀ i, ⌊(2 : ℝ) ^ d * u i⌋ = r i) →
      ∃ a : Fin n → Fin L,
        dist u (WithLp.toLp 2 fun i ↦
          ((r i : ℝ) + ((a i : ℝ) + 1 / 2) / (L : ℝ)) * dy d) ≤ dy d := by
    intro n hn u r hr
    have hmem : ∀ i, ∃ a : Fin L,
        |u i - ((r i : ℝ) + ((a : ℝ) + 1 / 2) / (L : ℝ)) * dy d| ≤ dy d / (L : ℝ) := by
      intro i
      let t : ℝ := (2 : ℝ) ^ d * u i - (r i : ℝ)
      have ht0 : 0 ≤ t := by
        unfold t
        rw [← hr i]
        exact sub_nonneg.mpr (Int.floor_le _)
      have ht1 : t < 1 := by
        unfold t
        rw [← hr i]
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ d * u i)]
      have hfl : ⌊(L : ℝ) * t⌋₊ < L := by
        have hlt : (L : ℝ) * t < (L : ℝ) := by nlinarith
        exact (Nat.floor_lt (mul_nonneg hL.le ht0)).mpr hlt
      refine ⟨⟨⌊(L : ℝ) * t⌋₊, hfl⟩, ?_⟩
      have hle1 : (⌊(L : ℝ) * t⌋₊ : ℝ) ≤ (L : ℝ) * t := Nat.floor_le (mul_nonneg hL.le ht0)
      have hle2 : (L : ℝ) * t < (⌊(L : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff : |t - (((⌊(L : ℝ) * t⌋₊ : ℝ) + 1 / 2) / (L : ℝ))| ≤ 1 / (L : ℝ) := by
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ hL]
          linarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL]
          linarith
      have hu_eq : u i - ((r i : ℝ) + (((⌊(L : ℝ) * t⌋₊ : ℝ) + 1 / 2) / (L : ℝ))) * dy d =
          (t - (((⌊(L : ℝ) * t⌋₊ : ℝ) + 1 / 2) / (L : ℝ))) * dy d := by
        unfold t
        rw [hdy]
        field_simp [h2d.ne']
        ring
      rw [hu_eq, abs_mul, abs_of_pos (dy_pos d)]
      calc
        _ ≤ (1 / (L : ℝ)) * dy d := mul_le_mul_of_nonneg_right hdiff (dy_pos d).le
        _ = dy d / (L : ℝ) := by ring
    choose a ha using hmem
    refine ⟨a, ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨(dy_pos d).le, ?_⟩
    have hsq : ∑ i : Fin n, ‖u i - ((r i : ℝ) + ((a i : ℝ) + 1 / 2) / (L : ℝ)) * dy d‖ ^ 2 ≤
        (n : ℝ) * (dy d / (L : ℝ)) ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin n, (dy d / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
        _ = _ := by simp
    have hnL : (n : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : n ≤ L * L := by
        calc n ≤ L := by omega
          _ = L * 1 := by ring
          _ ≤ L * L := Nat.mul_le_mul_left L (by omega)
      exact_mod_cast (by simpa [sq] using this : n ≤ L ^ 2)
    calc
      _ ≤ (n : ℝ) * (dy d / (L : ℝ)) ^ 2 := hsq
      _ = (n : ℝ) / (L : ℝ) ^ 2 * (dy d) ^ 2 := by ring
      _ ≤ 1 * (dy d) ^ 2 :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hnL) (sq_nonneg _)
      _ = (dy d) ^ 2 := one_mul _
  have hx1 : ∀ i, ⌊(2 : ℝ) ^ d * x.1 i⌋ = q.1 i := fun i ↦ by
    have := congrFun (congrArg Prod.fst hx) i
    simpa [spatialCube, spatialCell] using this
  have hx2 : ∀ j, ⌊(2 : ℝ) ^ d * x.2 j⌋ = q.2 j := fun j ↦ by
    have := congrFun (congrArg Prod.snd hx) j
    simpa [spatialCube, spatialCell] using this
  obtain ⟨a, ha⟩ := hcoord (by omega : k ≤ k + m) x.1 q.1 hx1
  obtain ⟨b, hb⟩ := hcoord (by omega : m ≤ k + m) x.2 q.2 hx2
  exact mem_iUnion.mpr ⟨(a, b), by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le ha hb⟩

private lemma spatialCube_mass_le {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (j : Fin N) (d : ℕ)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    (spatialMass F e j (spatialCube d q)).toReal ≤
      ((k + m + 1 : ℝ) ^ (k + m)) * (M : ℝ) * dy d ^ ctx.s := by
  let L : ℕ := k + m + 1
  let c : ((Fin k → Fin L) × (Fin m → Fin L)) → Z k m := fun idx ↦
    (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + ((idx.1 i : ℝ) + 1 / 2) / (L : ℝ)) * dy d,
     WithLp.toLp 2 fun j ↦ ((q.2 j : ℝ) + ((idx.2 j : ℝ) + 1 / 2) / (L : ℝ)) * dy d)
  have hcov : spatialCube d q ⊆ ⋃ idx ∈ (Finset.univ : Finset ((Fin k → Fin L) × (Fin m → Fin L))),
      Metric.closedBall (c idx) (dy d) := by
    intro x hx
    obtain ⟨idx, hidx⟩ := mem_iUnion.mp (spatialCube_subset_balls d q hx)
    exact mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hidx⟩
  have hcard : ((Finset.univ : Finset ((Fin k → Fin L) × (Fin m → Fin L))).card : ℝ) =
      (k + m + 1 : ℝ) ^ (k + m) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Nat.cast_mul, Nat.cast_pow, L]
    push_cast
    rw [pow_add]
  have hbound : spatialMass F e j (spatialCube d q) ≤
      ENNReal.ofReal (((k + m + 1 : ℝ) ^ (k + m)) * (M : ℝ) * dy d ^ ctx.s) := by
    calc
      spatialMass F e j (spatialCube d q)
          ≤ (F j).ξ.bind (F j).σ (spatialCube d q) := spatialMass_le F e j _
      _ ≤ (F j).ξ.bind (F j).σ (⋃ idx ∈ Finset.univ, Metric.closedBall (c idx) (dy d)) :=
          measure_mono hcov
      _ ≤ ∑ idx ∈ Finset.univ, (F j).ξ.bind (F j).σ (Metric.closedBall (c idx) (dy d)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _idx ∈ Finset.univ, ENNReal.ofReal ((M : ℝ) * dy d ^ ctx.s) :=
          Finset.sum_le_sum fun idx _ ↦ (F j).hμ_ball (dy d) (dy_pos d) (dy_le_one d) (c idx)
      _ = ((Finset.univ : Finset ((Fin k → Fin L) × (Fin m → Fin L))).card : ℝ≥0∞) *
            ENNReal.ofReal ((M : ℝ) * dy d ^ ctx.s) := by simp
      _ = ENNReal.ofReal (((k + m + 1 : ℝ) ^ (k + m)) * (M : ℝ) * dy d ^ ctx.s) := by
          rw [← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg M))
    (Real.rpow_nonneg (dy_pos d).le _))] at htr

private lemma jointS_eq_restrict {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    jointS F e i = (jointSpatialMeasure (F i).ξ (F i).σ).restrict (e.1 i) :=
  jointSpatialMeasure_restrictSpatialKernel (F i).ξ (F i).σ (e.1 i) (e.2 i)

private lemma weightAt_eq {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) :
    weightAt F e i = (jointSpatialMeasure (F i).ξ (F i).σ (e.1 i)).toReal := by
  rw [weightAt, jointS_eq_restrict, Measure.restrict_apply_univ]

private lemma weight_mono {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) {e₁ e₂ : Events k m N} (h : Refines e₁ e₂) :
    weight F e₁ ≤ weight F e₂ := by
  apply av_mono
  intro i
  rw [weightAt_eq, weightAt_eq]
  exact ENNReal.toReal_mono
    (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (F i).hΓ_mass) ENNReal.ofReal_lt_top).ne
    (measure_mono (h i))

private lemma weight_union_le {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e e₁ e₂ : Events k m N)
    (hcov : ∀ i, e.1 i ⊆ e₁.1 i ∪ e₂.1 i) :
    weight F e ≤ weight F e₁ + weight F e₂ := by
  rw [weight, weight, weight, ← av_add]
  apply av_mono
  intro i
  rw [weightAt_eq, weightAt_eq, weightAt_eq]
  have hfin : ∀ s, jointSpatialMeasure (F i).ξ (F i).σ s ≠ ⊤ := fun s ↦
    (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (F i).hΓ_mass) ENNReal.ofReal_lt_top).ne
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩)
    ((measure_mono (hcov i)).trans (measure_union_le _ _))
  rwa [ENNReal.toReal_add (hfin _) (hfin _)] at hle

private lemma spatialMass_eq_jointS {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N)
    {U : Set (Z k m)} (hU : MeasurableSet U) :
    spatialMass F e i U = jointS F e i (univ ×ˢ U) := by
  unfold spatialMass jointS
  rw [Measure.bind_apply hU (cutKernel F e i).measurable.aemeasurable,
    jointSpatialMeasure_apply _ _ (MeasurableSet.univ.prod hU)]
  congr 1
  ext A
  congr 1
  ext x
  simp

private lemma prior_apply_eq_toReal {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) (U : Set (Z k m)) :
    (prior F e i U).toReal =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val),
        (spatialMass F e j U).toReal := by
  have hfin : ∀ j, spatialMass F e j U ≠ ⊤ := fun j ↦
    (lt_of_le_of_lt (measure_mono (subset_univ U))
      (by rw [spatialMass_univ]; exact jointS_fin F e j)).ne
  unfold prior
  rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, measure_sum_apply_aux,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun j _ ↦ hfin j)]

private lemma prior_mono_events {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) {e₁ e₂ : Events k m N} (h : Refines e₁ e₂) (i : Fin N) :
    prior F e₁ i ≤ prior F e₂ i := by
  refine Measure.le_iff.mpr fun U hU ↦ ?_
  unfold prior
  rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_sum_apply_aux, measure_sum_apply_aux]
  gcongr with j _
  unfold spatialMass
  have hsm : (F j).ξ.bind (cutKernel F e₁ j) ≤ (F j).ξ.bind (cutKernel F e₂ j) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.bind_apply hs (cutKernel F e₁ j).measurable.aemeasurable,
      Measure.bind_apply hs (cutKernel F e₂ j).measurable.aemeasurable]
    refine lintegral_mono fun A ↦ ?_
    have hle : ((F j).σ A).restrict (Prod.mk A ⁻¹' e₁.1 j) ≤
        ((F j).σ A).restrict (Prod.mk A ⁻¹' e₂.1 j) :=
      Measure.restrict_mono (Set.preimage_mono (h j)) le_rfl
    exact hle s
  exact hsm

private lemma outKernel_mono_events {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) {e₁ e₂ : Events k m N} (h : Refines e₁ e₂) (i : Fin N) (A : Mat k m) :
    outKernel F e₁ i A ≤ outKernel F e₂ i A := by
  have hm : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hle : ((F i).σ A).restrict (Prod.mk A ⁻¹' e₁.1 i) ≤
      ((F i).σ A).restrict (Prod.mk A ⁻¹' e₂.1 i) :=
    Measure.restrict_mono (Set.preimage_mono (h i)) le_rfl
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  change (cutKernel F e₁ i A).map (PA A) s ≤ (cutKernel F e₂ i A).map (PA A) s
  rw [Measure.map_apply hm hs, Measure.map_apply hm hs]
  exact hle _

private lemma cellAv_ge_of_subset {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e g : Events k m N) (hg : Refines g e)
    (d : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hpoint : ∀ i, ∀ p ∈ g.1 i,
      ENNReal.ofReal L ≤ prior F e i (spatialCube d (spatialCell d p.2)) *
        outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))) :
    weight F g * L ≤ cellAv F e d := by
  rw [weight, cellAv, mul_comm, ← av_mul]
  apply av_mono
  intro i
  have hfin : (∫⁻ p, prior F e i (spatialCube d (spatialCell d p.2)) *
      outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))
        ∂(jointS F e i)) ≠ ⊤ := by
    have htop : ∀ᵐ p ∂(jointS F e i),
        prior F e i (spatialCube d (spatialCell d p.2)) *
        outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2))) ≤
        ENNReal.ofReal (weight F e) * ENNReal.ofReal (M : ℝ) := by
      have hA : ∀ᵐ p ∂(jointS F e i), (F i).σ p.1 univ ≤ ENNReal.ofReal (M : ℝ) := by
        have h1 : jointSpatialMeasure (F i).ξ (F i).σ
            {p | ¬ (F i).σ p.1 univ ≤ ENNReal.ofReal (M : ℝ)} = 0 := by
          have hm : MeasurableSet {A' : Mat k m | ¬ (F i).σ A' univ ≤ ENNReal.ofReal (M : ℝ)} :=
            (measurableSet_le ((F i).σ.measurable_coe MeasurableSet.univ) measurable_const).compl
          change jointSpatialMeasure (F i).ξ (F i).σ
            (Prod.fst ⁻¹' {A' : Mat k m | ¬ (F i).σ A' univ ≤ ENNReal.ofReal (M : ℝ)}) = 0
          rw [jointSpatialMeasure_apply _ _ (hm.preimage measurable_fst)]
          have hz : (fun A ↦ (F i).σ A (Prod.mk A ⁻¹' (Prod.fst ⁻¹'
              {A' : Mat k m | ¬ (F i).σ A' univ ≤ ENNReal.ofReal (M : ℝ)}))) =ᵐ[(F i).ξ] 0 := by
            filter_upwards [(F i).hσ_supp] with A hA
            have hemp : (Prod.mk A ⁻¹' (Prod.fst ⁻¹'
                {A' : Mat k m | ¬ (F i).σ A' univ ≤ ENNReal.ofReal (M : ℝ)}) : Set (Z k m)) = ∅ := by
              ext x
              simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
              exact hA.2.1
            change (F i).σ A (Prod.mk A ⁻¹' (Prod.fst ⁻¹'
              {A' : Mat k m | ¬ (F i).σ A' univ ≤ ENNReal.ofReal (M : ℝ)})) = 0
            rw [hemp, measure_empty]
          rw [lintegral_congr_ae hz]; simp
        rw [ae_iff]
        exact nonpos_iff_eq_zero.mp ((jointS_le F e i _).trans h1.le)
      filter_upwards [hA] with p hp
      apply mul_le_mul'
      · exact (measure_mono (subset_univ _)).trans (prior_univ F e i)
      · have hle : outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2))) ≤
            pushPAKernel (F i).σ p.1 univ :=
          (outKernel_le F e i p.1 _).trans (measure_mono (subset_univ _))
        have hpush : pushPAKernel (F i).σ p.1 univ = (F i).σ p.1 univ := by
          have hm : Measurable (PA p.1) :=
            (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
          change ((F i).σ p.1).map (PA p.1) univ = _
          rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
        rw [hpush] at hle
        exact hle.trans hp
    have hle : ∫⁻ p, prior F e i (spatialCube d (spatialCell d p.2)) *
        outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))
          ∂(jointS F e i) ≤
        ENNReal.ofReal (weight F e) * ENNReal.ofReal (M : ℝ) * jointS F e i univ := by
      calc
        _ ≤ ∫⁻ _p, ENNReal.ofReal (weight F e) * ENNReal.ofReal (M : ℝ) ∂(jointS F e i) :=
          lintegral_mono_ae htop
        _ = _ := by rw [lintegral_const]
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (jointS_fin F e i))).ne
  have hlow : ENNReal.ofReal (L * weightAt F g i) ≤
      ∫⁻ p, prior F e i (spatialCube d (spatialCell d p.2)) *
        outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))
          ∂(jointS F e i) := by
    calc
      ENNReal.ofReal (L * weightAt F g i)
          = ENNReal.ofReal L * jointS F g i univ := by
        rw [ENNReal.ofReal_mul hL, weightAt, ENNReal.ofReal_toReal (jointS_fin F g i).ne]
      _ = ∫⁻ _p, ENNReal.ofReal L ∂(jointS F g i) := (lintegral_const _).symm
      _ ≤ ∫⁻ p, prior F e i (spatialCube d (spatialCell d p.2)) *
          outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))
            ∂(jointS F g i) := by
        apply lintegral_mono_ae
        have hmem : ∀ᵐ p ∂(jointS F g i), p ∈ g.1 i := by
          rw [ae_iff, jointS_eq_restrict]
          change (jointSpatialMeasure (F i).ξ (F i).σ).restrict (g.1 i) (g.1 i)ᶜ = 0
          rw [Measure.restrict_apply (g.2 i).compl]
          simp
        filter_upwards [hmem] with p hp
        exact hpoint i p hp
      _ ≤ _ := lintegral_mono' (by
        rw [jointS_eq_restrict, jointS_eq_restrict]
        exact Measure.restrict_mono (hg i) le_rfl) le_rfl
  have hreal := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_ofReal (mul_nonneg hL (weightAt_nonneg F g i))] at hreal
  exact hreal

private lemma measurableSet_lowSpatial {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) (d : ℕ) (T : ℝ) :
    MeasurableSet {p : Mat k m × Z k m |
      (prior F e i (spatialCube d (spatialCell d p.2))).toReal < T} := by
  have heq : {p : Mat k m × Z k m |
      (prior F e i (spatialCube d (spatialCell d p.2))).toReal < T} =
      ⋃ q : (Fin k → ℤ) × (Fin m → ℤ),
        if (prior F e i (spatialCube d q)).toReal < T then univ ×ˢ spatialCube d q else ∅ := by
    ext ⟨A, x⟩
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      refine ⟨spatialCell d x, ?_⟩
      rw [if_pos h]
      exact ⟨mem_univ _, rfl⟩
    · rintro ⟨q, hq⟩
      by_cases h : (prior F e i (spatialCube d q)).toReal < T
      · rw [if_pos h] at hq
        have hx : spatialCell d x = q := hq.2
        rwa [hx]
      · rw [if_neg h] at hq
        exact hq.elim
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs
  · exact MeasurableSet.univ.prod (measurableSet_spatialCube d q)
  · exact MeasurableSet.empty

private lemma measurableSet_lowOut {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (i : Fin N) (d : ℕ) (T : ℝ) :
    MeasurableSet {p : Mat k m × Z k m |
      (outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))).toReal < T} := by
  have heq : {p : Mat k m × Z k m |
      (outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))).toReal < T} =
      ⋃ r : Fin m → ℤ,
        {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube d r ∧
          (outKernel F e i p.1 (outputCube d r)).toReal < T} := by
    ext ⟨A, x⟩
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      exact ⟨outputCell d (PA A x), rfl, h⟩
    · rintro ⟨r, hr1, hr2⟩
      have hcell : outputCell d (PA A x) = r := hr1
      rwa [hcell]
  rw [heq]
  refine MeasurableSet.iUnion fun r ↦ ?_
  have h1 : MeasurableSet {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube d r} :=
    (measurableSet_outputCube d r).preimage continuous_PA.measurable
  have h2 : MeasurableSet {p : Mat k m × Z k m | (outKernel F e i p.1 (outputCube d r)).toReal < T} :=
    measurableSet_lt
      (((outKernel F e i).measurable_coe (measurableSet_outputCube d r)).comp measurable_fst).ennreal_toReal
      measurable_const
  exact h1.inter h2

private lemma lowOut_cube_bound {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (e' : Events k m N)
    (he' : ∀ i, e'.1 i = e.1 i ∩ {p |
      (outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))).toReal < T}) :
    ∀ i, ∀ᵐ A ∂(F i).ξ, ∀ r : Fin m → ℤ,
      outKernel F e' i A (outputCube d r) ≤ ENNReal.ofReal T := by
  intro i
  filter_upwards [(F i).hσ_supp] with A hA r
  have hm : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hfin : outKernel F e i A (outputCube d r) ≠ ⊤ := by
    have hle : outKernel F e i A (outputCube d r) ≤ (F i).σ A univ := by
      calc
        _ ≤ pushPAKernel (F i).σ A (outputCube d r) := outKernel_le F e i A _
        _ ≤ pushPAKernel (F i).σ A univ := measure_mono (subset_univ _)
        _ = (F i).σ A univ := by
          change ((F i).σ A).map (PA A) univ = _
          rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact (lt_of_le_of_lt (hle.trans hA.2.1) ENNReal.ofReal_lt_top).ne
  by_cases hlt : (outKernel F e i A (outputCube d r)).toReal < T
  · have hsub : Refines e' e := fun j ↦ by rw [he' j]; exact inter_subset_left
    calc
      outKernel F e' i A (outputCube d r)
          ≤ outKernel F e i A (outputCube d r) := outKernel_mono_events F hsub i A _
      _ = ENNReal.ofReal (outKernel F e i A (outputCube d r)).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal hlt.le
  · have hempty : {x : Z k m | (A, x) ∈ e'.1 i} ∩ PA A ⁻¹' outputCube d r = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hx hcube
      rw [he' i] at hx
      have hcell : outputCell d (PA A x) = r := hcube
      have hx2 : (outKernel F e i A (outputCube d (outputCell d (PA A x)))).toReal < T := hx.2
      rw [hcell] at hx2
      exact hlt hx2
    have hzero : outKernel F e' i A (outputCube d r) = 0 := by
      change (cutKernel F e' i A).map (PA A) (outputCube d r) = 0
      rw [Measure.map_apply hm (measurableSet_outputCube d r)]
      change ((F i).σ A).restrict (Prod.mk A ⁻¹' e'.1 i) (PA A ⁻¹' outputCube d r) = 0
      rw [Measure.restrict_apply (hm (measurableSet_outputCube d r)), inter_comm]
      have heq_set : Prod.mk A ⁻¹' e'.1 i ∩ PA A ⁻¹' outputCube d r = ∅ := hempty
      rw [heq_set, measure_empty]
    rw [hzero]
    exact bot_le

private lemma lowSpatial_cube_bound {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (e' : Events k m N)
    (he' : ∀ i, e'.1 i = e.1 i ∩ {p |
      (prior F e i (spatialCube d (spatialCell d p.2))).toReal < T}) :
    ∀ i q, prior F e' i (spatialCube d q) ≤
      ENNReal.ofReal (T + (1 / (N : ℝ)) *
        (((k + m + 1 : ℝ) ^ (k + m)) * (M : ℝ) * dy d ^ ctx.s)) := by
  intro i q
  have hsub : Refines e' e := fun j ↦ by rw [he' j]; exact inter_subset_left
  let a : Fin N → ℝ := fun j ↦ (spatialMass F e' j (spatialCube d q)).toReal
  let B : ℝ := ((k + m + 1 : ℝ) ^ (k + m)) * (M : ℝ) * dy d ^ ctx.s
  have ha : ∀ j, 0 ≤ a j := fun _ ↦ ENNReal.toReal_nonneg
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg M)) (Real.rpow_nonneg (dy_pos d).le _)
  have hinc : ∀ j, a j ≤ B := fun j ↦ spatialCube_mass_le F e' j d q
  have hcut := prefix_average_cut a ha hT hB hinc
  have hfin : prior F e' i (spatialCube d q) ≠ ⊤ :=
    (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (prior_univ F e' i))
      ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [prior_apply_eq_toReal]
  have hsub_sum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦
        (1 / (N : ℝ)) * (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.val < j.val), a l) < T),
        a j := by
    let s := Finset.univ.filter (fun j : Fin N ↦
      (1 / (N : ℝ)) * (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.val < j.val), a l) < T)
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j
          ≤ ∑ j ∈ Finset.univ, a j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ ha j)
      _ = ∑ j ∈ s, a j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hjs
        by_contra hne
        have hpos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm hne)
        have hmpos : 0 < spatialMass F e' j (spatialCube d q) := by
          by_contra h0
          have heq0 : spatialMass F e' j (spatialCube d q) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          simp [a, heq0] at hpos
        rw [spatialMass_eq_jointS F e' j (measurableSet_spatialCube d q),
          jointS_eq_restrict, Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_spatialCube d q))] at hmpos
        have hne_set : ((univ ×ˢ spatialCube d q) ∩ e'.1 j).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hmpos
          exact lt_irrefl 0 hmpos
        obtain ⟨⟨A, x⟩, hx1, hx2⟩ := hne_set
        rw [he' j] at hx2
        have hcell : spatialCell d x = q := hx1.2
        have hlt : (prior F e j (spatialCube d q)).toReal < T := by
          have hx2' : (prior F e j (spatialCube d (spatialCell d x))).toReal < T := hx2.2
          rwa [hcell] at hx2'
        have hle_pr : (prior F e' j (spatialCube d q)).toReal ≤
            (prior F e j (spatialCube d q)).toReal := by
          apply ENNReal.toReal_mono
          · exact (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (prior_univ F e j))
              ENNReal.ofReal_lt_top).ne
          · exact prior_mono_events F hsub j (spatialCube d q)
        rw [prior_apply_eq_toReal] at hle_pr
        exact hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle_pr hlt⟩)
  exact (mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans hcut

private lemma fits_of_cube_bounds {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) (d : ℕ) {Q P : ℝ}
    (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hsp : ∀ i q, prior F e i (spatialCube d q) ≤ ENNReal.ofReal Q)
    (hout : ∀ i, ∀ᵐ A ∂(F i).ξ, ∀ r, outKernel F e i A (outputCube d r) ≤ ENNReal.ofReal P) :
    Fits F e d ((5 : ℝ) ^ (k + m) * Q) ((5 : ℝ) ^ m * P) := by
  obtain ⟨Cs, _, hCs⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨Co, _, hCo⟩ := ballBound_of_outputCube_bound (m := m)
  -- Use exact constants directly via ballBound_of_spatialCube_bound's 5^(k+m) and 5^m
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro i x
    -- cover closedBall x (dy d) by 5^(k+m) spatial cubes
    let q0 := spatialCell d x
    let S1 : Finset (Fin k → ℤ) :=
      Fintype.piFinset fun j : Fin k ↦ Finset.Icc (q0.1 j - 2) (q0.1 j + 2)
    let S2 : Finset (Fin m → ℤ) :=
      Fintype.piFinset fun j : Fin m ↦ Finset.Icc (q0.2 j - 2) (q0.2 j + 2)
    have hcov : Metric.closedBall x (dy d) ⊆ ⋃ q ∈ (S1 ×ˢ S2), spatialCube d q := by
      intro y hy
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hy
      refine mem_iUnion₂.mpr ⟨spatialCell d y, ?_, rfl⟩
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, S1, S2]
      have hfloor : ∀ {a b : ℝ}, |a - b| ≤ dy d →
          ⌊(2 : ℝ) ^ d * b⌋ - 2 ≤ ⌊(2 : ℝ) ^ d * a⌋ ∧
          ⌊(2 : ℝ) ^ d * a⌋ ≤ ⌊(2 : ℝ) ^ d * b⌋ + 2 := fun {a b} hab ↦ by
        have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hmul : |(2 : ℝ) ^ d * a - (2 : ℝ) ^ d * b| ≤ 1 := by
          rw [show (2 : ℝ) ^ d * a - (2 : ℝ) ^ d * b = (2 : ℝ) ^ d * (a - b) by ring,
            abs_mul, abs_of_pos h2d]
          calc
            (2 : ℝ) ^ d * |a - b| ≤ (2 : ℝ) ^ d * dy d := by gcongr
            _ = 1 := by rw [dy, zpow_neg, zpow_natCast, mul_inv_cancel₀ h2d.ne']
        rw [abs_le] at hmul
        have hb1 := Int.floor_le ((2 : ℝ) ^ d * b)
        have hb2 := Int.lt_floor_add_one ((2 : ℝ) ^ d * b)
        constructor
        · apply Int.le_floor.mpr; push_cast; linarith
        · have hlt_fl : (2 : ℝ) ^ d * a < ((⌊(2 : ℝ) ^ d * b⌋ + 2 + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt_fl)
      refine ⟨fun j ↦ hfloor ?_, fun j ↦ hfloor ?_⟩
      · have h1 : ‖(y.1 - x.1) j‖ ≤ ‖y.1 - x.1‖ := PiLp.norm_apply_le (y.1 - x.1) j
        simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.1
      · have h1 : ‖(y.2 - x.2) j‖ ≤ ‖y.2 - x.2‖ := PiLp.norm_apply_le (y.2 - x.2) j
        simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.2
    have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
      rw [Int.card_Icc]; omega
    have hcard : ((S1 ×ˢ S2).card : ℝ) = (5 : ℝ) ^ (k + m) := by
      simp only [Finset.card_product, S1, S2, Fintype.card_piFinset, hfive, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    calc
      prior F e i (Metric.closedBall x (dy d))
          ≤ prior F e i (⋃ q ∈ (S1 ×ˢ S2), spatialCube d q) := measure_mono hcov
      _ ≤ ∑ q ∈ (S1 ×ˢ S2), prior F e i (spatialCube d q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ (S1 ×ˢ S2), ENNReal.ofReal Q := Finset.sum_le_sum fun q _ ↦ hsp i q
      _ = ((S1 ×ˢ S2).card : ℝ≥0∞) * ENNReal.ofReal Q := by simp
      _ = ENNReal.ofReal ((5 : ℝ) ^ (k + m) * Q) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]
  · intro i
    filter_upwards [hout i] with A hA u
    let q0 := outputCell d u
    let S : Finset (Fin m → ℤ) :=
      Fintype.piFinset fun j : Fin m ↦ Finset.Icc (q0 j - 2) (q0 j + 2)
    have hcov : Metric.closedBall u (dy d) ⊆ ⋃ q ∈ S, outputCube d q := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      refine mem_iUnion₂.mpr ⟨outputCell d v, ?_, rfl⟩
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, S]
      intro j
      have h1 : ‖(v - u) j‖ ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) j
      have hab : |v j - u j| ≤ dy d := by simpa [Real.norm_eq_abs] using h1.trans hv
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hmul : |(2 : ℝ) ^ d * v j - (2 : ℝ) ^ d * u j| ≤ 1 := by
        rw [show (2 : ℝ) ^ d * v j - (2 : ℝ) ^ d * u j = (2 : ℝ) ^ d * (v j - u j) by ring,
          abs_mul, abs_of_pos h2d]
        calc
          (2 : ℝ) ^ d * |v j - u j| ≤ (2 : ℝ) ^ d * dy d := by gcongr
          _ = 1 := by rw [dy, zpow_neg, zpow_natCast, mul_inv_cancel₀ h2d.ne']
      rw [abs_le] at hmul
      have hb1 := Int.floor_le ((2 : ℝ) ^ d * u j)
      have hb2 := Int.lt_floor_add_one ((2 : ℝ) ^ d * u j)
      constructor
      · apply Int.le_floor.mpr
        simp only [q0, outputCell]
        push_cast
        linarith
      · have hlt_fl : (2 : ℝ) ^ d * v j < ((q0 j + 2 + 1 : ℤ) : ℝ) := by
          simp only [q0, outputCell]
          push_cast
          linarith
        exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt_fl)
    have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
      rw [Int.card_Icc]; omega
    have hcard : (S.card : ℝ) = (5 : ℝ) ^ m := by
      simp only [S, Fintype.card_piFinset, hfive, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    calc
      outKernel F e i A (Metric.closedBall u (dy d))
          ≤ outKernel F e i A (⋃ q ∈ S, outputCube d q) := measure_mono hcov
      _ ≤ ∑ q ∈ S, outKernel F e i A (outputCube d q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ S, ENNReal.ofReal P := Finset.sum_le_sum fun q _ ↦ hA q
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal P := by simp
      _ = ENNReal.ofReal ((5 : ℝ) ^ m * P) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]

private lemma mesh_record_lower_bound {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) {A : ℕ} (hA : 1 < A)
    {cfin : ℝ} (hcfin : 0 < cfin) :
    let ρ := ctx.η / 16
    ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (_ : 1 ≤ N)
        (_ : dy n ^ (-((A * (k + m) + 5 : ℕ) : ℝ)) ≤ (N : ℝ))
        (nonbot : Finset ((Fin k → ℤ) × (Fin m → ℤ)))
        (b : ((Fin k → ℤ) × (Fin m → ℤ)) → ℝ)
        (F : Batch ctx M N) (e : Events k m N),
        (∀ q ∈ nonbot, 0 < b q) →
        (∑ q ∈ nonbot, b q ≤ 2 * (M : ℝ)) →
        (∀ i (q : (Fin k → ℤ) × (Fin m → ℤ)),
          if q ∈ nonbot then
            b q / 2 ≤ ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ∧
              ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ≤ b q
          else
            ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ≤
              dy n ^ ((k + m + 2 : ℕ) : ℝ)) →
        (∀ i, e.1 i ⊆ ctx.badProdEvent M (F i) n) →
        cfin * dy n ^ ctx.v ≤ weight F e →
        dy n ^ (ctx.v + 1) ≤ weight F e ∧
          (dy n ^ (-ρ)) ^ 4 * (weight F e * scaleCost ctx n n) ≤ cellAv F e n := by
  classical
  let ρ := ctx.η / 16
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨Rs, _, hRs, _, hKs, _⟩ := chart_radii ctx
  obtain ⟨Cs, hCs, hScard⟩ := spatialCell_closedBall_card_le (k := k) (m := m) hRs
  have h4 := eventually_large_inverse_power (a := 1) one_pos
    (show 0 < 1 / cfin by positivity)
  have h5 := eventually_large_inverse_power (a := 2 - ctx.v)
    (by unfold Sec4ChartCtx.v; linarith [ctx.hv_lt2])
    (show 0 < 8 * Cs / cfin by positivity)
  have h6 := eventually_large_inverse_power (a := 3) (by norm_num)
    (show 0 < 16 * (M : ℝ) / cfin by positivity)
  have h7 := eventually_large_inverse_power (a := 3 * ctx.η / 4)
    (show (0 : ℝ) < 3 * ctx.η / 4 by linarith [ctx.hη0])
    (show (0 : ℝ) < 256 * (M : ℝ) ^ 3 / cfin ^ 2 from
      div_pos (mul_pos (by norm_num) (pow_pos hMp 3)) (pow_pos hcfin 2))
  filter_upwards [h4, h5, h6, h7] with n hn4 hn5 hn6 hn7
  intro N hN hNlow nonbot b F e hb hbsum hbins hbad hw_cfin
  have hr : 0 < dy n := dy_pos n
  have hr1 : dy n ≤ 1 := dy_le_one n
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw0 : 0 < weight F e :=
    lt_of_lt_of_le (mul_pos hcfin (Real.rpow_pos_of_pos hr _)) hw_cfin
  have hw_v1 : dy n ^ (ctx.v + 1) ≤ weight F e := by
    have hdy_lt : dy n ≤ cfin := by
      have h1' : (1 / cfin) < (dy n)⁻¹ := by
        simpa [Real.rpow_neg hr.le, Real.rpow_one] using hn4
      rw [one_div, inv_lt_inv₀ hcfin hr] at h1'
      exact h1'.le
    rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_right hdy_lt (Real.rpow_nonneg hr.le _)).trans hw_cfin
  let δ_in : ℝ := weight F e / (16 * (M : ℝ))
  let δ_out : ℝ := weight F e / (8 * (M : ℝ) ^ 2)
  have hδin : 0 < δ_in := by unfold δ_in; positivity
  have hδout : 0 < δ_out := by unfold δ_out; positivity
  have hmeas_nb : MeasurableSet {p : Mat k m × Z k m | spatialCell n p.2 ∉ nonbot} := by
    have heq : {p : Mat k m × Z k m | spatialCell n p.2 ∈ nonbot} =
        ⋃ q ∈ nonbot, univ ×ˢ spatialCube n q := by
      ext ⟨A, x⟩
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_univ, true_and]
      exact ⟨fun h ↦ ⟨spatialCell n x, h, rfl⟩, fun ⟨q, hq, hx⟩ ↦ by rwa [show spatialCell n x = q from hx]⟩
    have hm : MeasurableSet {p : Mat k m × Z k m | spatialCell n p.2 ∈ nonbot} := by
      rw [heq]
      exact Finset.measurableSet_biUnion nonbot fun q _ ↦
        MeasurableSet.univ.prod (measurableSet_spatialCube n q)
    exact hm.compl
  let eB1 : Events k m N :=
    ⟨fun i ↦ e.1 i ∩ {p | spatialCell n p.2 ∉ nonbot},
     fun i ↦ (e.2 i).inter hmeas_nb⟩
  have hB1 : weight F eB1 ≤ (1 / 8) * weight F e := by
    have hcard_n := hScard n
    let occ : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := hcard_n.1.toFinset
    have hocc_card : (occ.card : ℝ) ≤ Cs * dy n ^ (-((k + m : ℕ) : ℝ)) := by
      have : (occ.card : ℕ) = (spatialCell n '' Metric.closedBall (0 : Z k m) Rs).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hcard_n.1]
      rw [this]
      exact hcard_n.2
    have hB1_at : ∀ i, weightAt F eB1 i ≤ Cs * dy n ^ (2 : ℝ) := by
      intro i
      have hsupp_ball : jointSpatialMeasure (F i).ξ (F i).σ (univ ×ˢ (Metric.closedBall (0 : Z k m) Rs)ᶜ) = 0 := by
        rw [jointSpatialMeasure_apply _ _ (MeasurableSet.univ.prod measurableSet_closedBall.compl)]
        have hz : (fun A ↦ (F i).σ A (Prod.mk A ⁻¹' (univ ×ˢ (Metric.closedBall (0 : Z k m) Rs)ᶜ))) =ᵐ[(F i).ξ] 0 := by
          filter_upwards [(F i).hσ_supp] with A hA
          have hsub : Prod.mk A ⁻¹' (univ ×ˢ (Metric.closedBall (0 : Z k m) Rs)ᶜ) ⊆ ctx.K''ᶜ := by
            intro x hx hxK
            exact hx.2 (hKs hxK)
          exact measure_mono_null hsub hA.1
        rw [lintegral_congr_ae hz]; simp
      have hcov : eB1.1 i ⊆ (univ ×ˢ (Metric.closedBall (0 : Z k m) Rs)ᶜ) ∪
          ⋃ q ∈ occ \ nonbot, univ ×ˢ spatialCube n q := by
        intro ⟨A, x⟩ hx
        by_cases hball : x ∈ Metric.closedBall (0 : Z k m) Rs
        · refine Or.inr (mem_iUnion₂.mpr ⟨spatialCell n x, ?_, mem_univ _, rfl⟩)
          exact Finset.mem_sdiff.mpr ⟨hcard_n.1.mem_toFinset.mpr ⟨x, hball, rfl⟩, hx.2⟩
        · exact Or.inl ⟨mem_univ _, hball⟩
      have hle : jointSpatialMeasure (F i).ξ (F i).σ (eB1.1 i) ≤
          ENNReal.ofReal (Cs * dy n ^ (2 : ℝ)) := by
        calc
          jointSpatialMeasure (F i).ξ (F i).σ (eB1.1 i)
              ≤ jointSpatialMeasure (F i).ξ (F i).σ (univ ×ˢ (Metric.closedBall (0 : Z k m) Rs)ᶜ) +
                jointSpatialMeasure (F i).ξ (F i).σ (⋃ q ∈ occ \ nonbot, univ ×ˢ spatialCube n q) :=
            (measure_mono hcov).trans (measure_union_le _ _)
          _ = jointSpatialMeasure (F i).ξ (F i).σ (⋃ q ∈ occ \ nonbot, univ ×ˢ spatialCube n q) := by
            rw [hsupp_ball, zero_add]
          _ ≤ ∑ q ∈ occ \ nonbot, jointSpatialMeasure (F i).ξ (F i).σ (univ ×ˢ spatialCube n q) :=
            measure_biUnion_finset_le _ _
          _ = ∑ q ∈ occ \ nonbot, (F i).ξ.bind (F i).σ (spatialCube n q) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Measure.bind_apply (measurableSet_spatialCube n q) (F i).σ.measurable.aemeasurable,
              jointSpatialMeasure_apply _ _ (MeasurableSet.univ.prod (measurableSet_spatialCube n q))]
            congr 1; ext A; congr 1; ext x; simp
          _ ≤ ∑ _q ∈ occ \ nonbot, ENNReal.ofReal (dy n ^ ((k + m + 2 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_not : q ∉ nonbot := (Finset.mem_sdiff.mp hq).2
            have hbin := hbins i q
            rw [if_neg hq_not] at hbin
            have hfin_q : (F i).ξ.bind (F i).σ (spatialCube n q) ≠ ⊤ := by
              have hle_tot : (F i).ξ.bind (F i).σ (spatialCube n q) ≤
                  jointSpatialMeasure (F i).ξ (F i).σ univ := by
                rw [Measure.bind_apply (measurableSet_spatialCube n q) (F i).σ.measurable.aemeasurable,
                  jointSpatialMeasure_apply _ _ MeasurableSet.univ]
                exact lintegral_mono fun A ↦ measure_mono (subset_univ _)
              exact (lt_of_le_of_lt (hle_tot.trans (F i).hΓ_mass) ENNReal.ofReal_lt_top).ne
            rw [← ENNReal.ofReal_toReal hfin_q]
            exact ENNReal.ofReal_le_ofReal hbin
          _ = ((occ \ nonbot).card : ℝ≥0∞) * ENNReal.ofReal (dy n ^ ((k + m + 2 : ℕ) : ℝ)) := by simp
          _ ≤ ENNReal.ofReal (Cs * dy n ^ (-((k + m : ℕ) : ℝ))) *
                ENNReal.ofReal (dy n ^ ((k + m + 2 : ℕ) : ℝ)) := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            apply ENNReal.ofReal_le_ofReal
            exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hocc_card
          _ = ENNReal.ofReal (Cs * dy n ^ (2 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hr]
            have hexp : -((k + m : ℕ) : ℝ) + ((k + m + 2 : ℕ) : ℝ) = (2 : ℝ) := by
              push_cast; ring
            rw [hexp]
      rw [weightAt_eq]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have havg : weight F eB1 ≤ Cs * dy n ^ (2 : ℝ) := by
      unfold weight
      rw [← av_const hN (Cs * dy n ^ (2 : ℝ))]
      exact av_mono hB1_at
    have hCs_le : Cs * dy n ^ (2 : ℝ) ≤ (1 / 8) * (cfin * dy n ^ ctx.v) := by
      have h1' : 8 * Cs / cfin < (dy n ^ (2 - ctx.v))⁻¹ := by
        rwa [← Real.rpow_neg hr.le]
      have h2' : (8 * Cs / cfin) * dy n ^ (2 - ctx.v) < 1 := by
        have hmul := mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hr (2 - ctx.v))
        rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr (2 - ctx.v)).ne'] at hmul
      have h3' : Cs * dy n ^ (2 - ctx.v) ≤ (1 / 8) * cfin := by
        have := mul_le_mul_of_nonneg_right h2'.le hcfin.le
        field_simp [hcfin.ne'] at this
        linarith
      calc
        Cs * dy n ^ (2 : ℝ) = (Cs * dy n ^ (2 - ctx.v)) * dy n ^ ctx.v := by
          rw [mul_assoc, ← Real.rpow_add hr]; congr 2; ring
        _ ≤ ((1 / 8) * cfin) * dy n ^ ctx.v :=
          mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hr.le _)
        _ = (1 / 8) * (cfin * dy n ^ ctx.v) := by ring
    exact havg.trans (hCs_le.trans (by gcongr))
  have hmeas_B2 : ∀ i, MeasurableSet {p : Mat k m × Z k m |
      spatialCell n p.2 ∈ nonbot ∧
      (prior F e i (spatialCube n (spatialCell n p.2))).toReal < δ_in * b (spatialCell n p.2)} := by
    intro i
    have heq : {p : Mat k m × Z k m | spatialCell n p.2 ∈ nonbot ∧
        (prior F e i (spatialCube n (spatialCell n p.2))).toReal < δ_in * b (spatialCell n p.2)} =
        ⋃ q ∈ nonbot,
          if (prior F e i (spatialCube n q)).toReal < δ_in * b q then univ ×ˢ spatialCube n q else ∅ := by
      ext ⟨A, x⟩
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨hq, hlt⟩
        refine ⟨spatialCell n x, hq, ?_⟩
        rw [if_pos hlt]; exact ⟨mem_univ _, rfl⟩
      · rintro ⟨q, hq, hx⟩
        by_cases h : (prior F e i (spatialCube n q)).toReal < δ_in * b q
        · rw [if_pos h] at hx
          have hcell : spatialCell n x = q := hx.2
          rw [hcell]; exact ⟨hq, h⟩
        · rw [if_neg h] at hx; exact hx.elim
    rw [heq]
    refine Finset.measurableSet_biUnion nonbot fun q _ ↦ ?_
    split_ifs
    · exact MeasurableSet.univ.prod (measurableSet_spatialCube n q)
    · exact MeasurableSet.empty
  let eB2 : Events k m N :=
    ⟨fun i ↦ e.1 i ∩ {p | spatialCell n p.2 ∈ nonbot ∧
        (prior F e i (spatialCube n (spatialCell n p.2))).toReal < δ_in * b (spatialCell n p.2)},
     fun i ↦ (e.2 i).inter (hmeas_B2 i)⟩
  have hB2 : weight F eB2 ≤ (1 / 4) * weight F e := by
    have hB2_sum : weight F eB2 ≤ ∑ q ∈ nonbot, (δ_in * b q + (1 / (N : ℝ)) * b q) := by
      have hterm : ∀ i, weightAt F eB2 i ≤
          ∑ q ∈ nonbot, if (prior F e i (spatialCube n q)).toReal < δ_in * b q
            then (spatialMass F e i (spatialCube n q)).toReal else 0 := by
        intro i
        have hcov : eB2.1 i ⊆ ⋃ q ∈ nonbot,
            if (prior F e i (spatialCube n q)).toReal < δ_in * b q
              then e.1 i ∩ (univ ×ˢ spatialCube n q) else ∅ := by
          intro ⟨A, x⟩ hx
          refine mem_iUnion₂.mpr ⟨spatialCell n x, hx.2.1, ?_⟩
          rw [if_pos hx.2.2]
          exact ⟨hx.1, mem_univ _, rfl⟩
        have hle : jointSpatialMeasure (F i).ξ (F i).σ (eB2.1 i) ≤
            ∑ q ∈ nonbot, if (prior F e i (spatialCube n q)).toReal < δ_in * b q
              then spatialMass F e i (spatialCube n q) else 0 := by
          calc
            jointSpatialMeasure (F i).ξ (F i).σ (eB2.1 i)
                ≤ ∑ q ∈ nonbot, jointSpatialMeasure (F i).ξ (F i).σ
                    (if (prior F e i (spatialCube n q)).toReal < δ_in * b q
                      then e.1 i ∩ (univ ×ˢ spatialCube n q) else ∅) :=
              (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
            _ = _ := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs
              · rw [spatialMass_eq_jointS F e i (measurableSet_spatialCube n q),
                  jointS_eq_restrict,
                  Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_spatialCube n q)),
                  inter_comm]
              · simp
        have hfin_s : ∀ q ∈ nonbot,
            (if (prior F e i (spatialCube n q)).toReal < δ_in * b q
              then spatialMass F e i (spatialCube n q) else 0) ≠ ⊤ := fun q _ ↦ by
          split_ifs
          · exact (lt_of_le_of_lt (measure_mono (subset_univ _))
              (by rw [spatialMass_univ]; exact jointS_fin F e i)).ne
          · simp
        rw [weightAt_eq]
        have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun q hq ↦ (hfin_s q hq).lt_top).ne hle
        rw [ENNReal.toReal_sum hfin_s] at htr
        refine htr.trans (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_))
        split_ifs <;> simp
      calc
        weight F eB2
            ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ∑ q ∈ nonbot,
                if (prior F e i (spatialCube n q)).toReal < δ_in * b q
                  then (spatialMass F e i (spatialCube n q)).toReal else 0 :=
          av_mono hterm
        _ = ∑ q ∈ nonbot, (1 / (N : ℝ)) * ∑ i : Fin N,
              if (prior F e i (spatialCube n q)).toReal < δ_in * b q
                then (spatialMass F e i (spatialCube n q)).toReal else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ q ∈ nonbot, (δ_in * b q + (1 / (N : ℝ)) * b q) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          let a : Fin N → ℝ := fun j ↦ (spatialMass F e j (spatialCube n q)).toReal
          have hbin : ∀ j, a j ≤ b q := fun j ↦ by
            have h1' := (hbins j q)
            rw [if_pos hq] at h1'
            have hfin_j : (F j).ξ.bind (F j).σ (spatialCube n q) ≠ ⊤ := by
              have hle_tot : (F j).ξ.bind (F j).σ (spatialCube n q) ≤
                  jointSpatialMeasure (F j).ξ (F j).σ univ := by
                rw [Measure.bind_apply (measurableSet_spatialCube n q) (F j).σ.measurable.aemeasurable,
                  jointSpatialMeasure_apply _ _ MeasurableSet.univ]
                exact lintegral_mono fun A ↦ measure_mono (subset_univ _)
              exact (lt_of_le_of_lt (hle_tot.trans (F j).hΓ_mass) ENNReal.ofReal_lt_top).ne
            exact (ENNReal.toReal_mono hfin_j (spatialMass_le F e j _)).trans h1'.2
          have hcut := prefix_average_cut a (fun _ ↦ ENNReal.toReal_nonneg)
            (mul_nonneg hδin.le (hb q hq).le) (hb q hq).le hbin
          have heq_f : ∑ i : Fin N,
              (if (prior F e i (spatialCube n q)).toReal < δ_in * b q then a i else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦
                (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), a j) <
                  δ_in * b q), a i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [prior_apply_eq_toReal]
          rw [heq_f]
          exact hcut
    have hN_small : (1 / (N : ℝ)) * (2 * (M : ℝ)) ≤ (1 / 8) * weight F e := by
      have hN_inv : 1 / (N : ℝ) ≤ dy n ^ ((A * (k + m) + 5 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hNp]
        have h1' := mul_le_mul_of_nonneg_right hNlow (Real.rpow_nonneg hr.le ((A * (k + m) + 5 : ℕ) : ℝ))
        rw [mul_comm (N : ℝ), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero] at h1'
        exact h1'
      have hexp : ctx.v + 3 ≤ ((A * (k + m) + 5 : ℕ) : ℝ) := by
        have hv2 : ctx.v < 2 := ctx.hv_lt2
        have h5 : (5 : ℝ) ≤ ((A * (k + m) + 5 : ℕ) : ℝ) := by
          exact_mod_cast (show 5 ≤ A * (k + m) + 5 by omega)
        linarith
      have h3_le : 16 * (M : ℝ) * dy n ^ (3 : ℝ) ≤ cfin := by
        have h1' : 16 * (M : ℝ) / cfin < (dy n ^ (3 : ℝ))⁻¹ := by
          simpa [Real.rpow_neg hr.le] using hn6
        have hmul := mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hr (3 : ℝ))
        rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr (3 : ℝ)).ne'] at hmul
        have h3' := mul_le_mul_of_nonneg_right hmul.le hcfin.le
        field_simp [hcfin.ne'] at h3'
        linarith
      calc
        (1 / (N : ℝ)) * (2 * (M : ℝ))
            ≤ dy n ^ (ctx.v + 3) * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (hN_inv.trans (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp)) (by positivity)
        _ = (1 / 8) * ((16 * (M : ℝ) * dy n ^ (3 : ℝ)) * dy n ^ ctx.v) := by
          rw [Real.rpow_add hr]; ring
        _ ≤ (1 / 8) * (cfin * dy n ^ ctx.v) := by gcongr
        _ ≤ (1 / 8) * weight F e := by gcongr
    calc
      weight F eB2 ≤ ∑ q ∈ nonbot, (δ_in + 1 / (N : ℝ)) * b q := by
        refine hB2_sum.trans (le_of_eq (Finset.sum_congr rfl fun q _ ↦ by ring))
      _ = (δ_in + 1 / (N : ℝ)) * ∑ q ∈ nonbot, b q := (Finset.mul_sum _ _ _).symm
      _ ≤ (δ_in + 1 / (N : ℝ)) * (2 * (M : ℝ)) := by gcongr
      _ = (1 / 8) * weight F e + (1 / (N : ℝ)) * (2 * (M : ℝ)) := by
        unfold δ_in; field_simp [hMp.ne']; ring
      _ ≤ (1 / 8) * weight F e + (1 / 8) * weight F e := by linarith
      _ = (1 / 4) * weight F e := by ring
  have hmeas_B3 : ∀ i, MeasurableSet {p : Mat k m × Z k m |
      (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal <
      δ_out * (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal} := by
    intro i
    have heq : {p : Mat k m × Z k m |
        (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal <
        δ_out * (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal} =
        ⋃ r : Fin m → ℤ, {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube n r ∧
          (outKernel F e i p.1 (outputCube n r)).toReal <
          δ_out * (pushPAKernel (F i).σ p.1 (outputCube n r)).toReal} := by
      ext ⟨A, x⟩
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h; exact ⟨outputCell n (PA A x), rfl, h⟩
      · rintro ⟨r, hr1, hr2⟩
        have hcell : outputCell n (PA A x) = r := hr1
        rwa [hcell]
    rw [heq]
    refine MeasurableSet.iUnion fun r ↦ ?_
    have h1' : MeasurableSet {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube n r} :=
      (measurableSet_outputCube n r).preimage continuous_PA.measurable
    have h2' : MeasurableSet {p : Mat k m × Z k m |
        (outKernel F e i p.1 (outputCube n r)).toReal <
        δ_out * (pushPAKernel (F i).σ p.1 (outputCube n r)).toReal} :=
      measurableSet_lt
        (((outKernel F e i).measurable_coe (measurableSet_outputCube n r)).comp measurable_fst).ennreal_toReal
        (measurable_const.mul
          (((pushPAKernel (F i).σ).measurable_coe (measurableSet_outputCube n r)).comp measurable_fst).ennreal_toReal)
    exact h1'.inter h2'
  let eB3 : Events k m N :=
    ⟨fun i ↦ e.1 i ∩ {p |
        (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal <
        δ_out * (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal},
     fun i ↦ (e.2 i).inter (hmeas_B3 i)⟩
  have hB3 : weight F eB3 ≤ (1 / 8) * weight F e := by
    have hB3_at : ∀ i, weightAt F eB3 i ≤ (1 / 8) * weight F e := by
      intro i
      have hle : jointSpatialMeasure (F i).ξ (F i).σ (eB3.1 i) ≤
          ENNReal.ofReal ((1 / 8) * weight F e) := by
        rw [jointSpatialMeasure_apply _ _ (eB3.2 i)]
        have hslice : ∀ᵐ A ∂(F i).ξ,
            (F i).σ A {x | (A, x) ∈ eB3.1 i} ≤ ENNReal.ofReal (δ_out * (M : ℝ)) := by
          filter_upwards [(F i).hσ_supp] with A hA
          have hm : Measurable (PA A) :=
            (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
          let badR (r : Fin m → ℤ) : Prop :=
            (outKernel F e i A (outputCube n r)).toReal <
              δ_out * (pushPAKernel (F i).σ A (outputCube n r)).toReal
          have hsub_x : {x : Z k m | (A, x) ∈ eB3.1 i} ⊆
              ⋃ r : Fin m → ℤ, if badR r then {x | (A, x) ∈ e.1 i} ∩ PA A ⁻¹' outputCube n r else ∅ := by
            intro x hx
            refine mem_iUnion.mpr ⟨outputCell n (PA A x), ?_⟩
            have hbx : badR (outputCell n (PA A x)) := hx.2
            rw [if_pos hbx]
            exact ⟨hx.1, rfl⟩
          have hdisj : Pairwise (fun r₁ r₂ : Fin m → ℤ ↦ Disjoint (outputCube n r₁) (outputCube n r₂)) :=
            fun r₁ r₂ hne ↦ outputCube_disjoint hne
          have hsum_push : ∑' r : Fin m → ℤ, pushPAKernel (F i).σ A (outputCube n r) ≤
              ENNReal.ofReal (M : ℝ) := by
            rw [← measure_iUnion hdisj (fun r ↦ measurableSet_outputCube n r)]
            calc
              pushPAKernel (F i).σ A (⋃ r, outputCube n r)
                  ≤ pushPAKernel (F i).σ A univ := measure_mono (subset_univ _)
              _ = (F i).σ A univ := by
                change ((F i).σ A).map (PA A) univ = _
                rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
              _ ≤ ENNReal.ofReal (M : ℝ) := hA.2.1
          calc
            (F i).σ A {x | (A, x) ∈ eB3.1 i}
                ≤ ∑' r : Fin m → ℤ, (F i).σ A
                    (if badR r then {x | (A, x) ∈ e.1 i} ∩ PA A ⁻¹' outputCube n r else ∅) :=
              (measure_mono hsub_x).trans (measure_iUnion_le _)
            _ ≤ ∑' r : Fin m → ℤ, ENNReal.ofReal δ_out * pushPAKernel (F i).σ A (outputCube n r) := by
              refine ENNReal.tsum_le_tsum fun r ↦ ?_
              by_cases hr_bad : badR r
              · rw [if_pos hr_bad]
                have heq_out : (F i).σ A ({x | (A, x) ∈ e.1 i} ∩ PA A ⁻¹' outputCube n r) =
                    outKernel F e i A (outputCube n r) := by
                  change _ = (cutKernel F e i A).map (PA A) (outputCube n r)
                  rw [Measure.map_apply hm (measurableSet_outputCube n r)]
                  change _ = ((F i).σ A).restrict (Prod.mk A ⁻¹' e.1 i) (PA A ⁻¹' outputCube n r)
                  rw [Measure.restrict_apply (hm (measurableSet_outputCube n r)), inter_comm]
                  rfl
                rw [heq_out]
                have hfin_out : outKernel F e i A (outputCube n r) ≠ ⊤ := by
                  have h1' : outKernel F e i A (outputCube n r) ≤ (F i).σ A univ := by
                    calc
                      _ ≤ pushPAKernel (F i).σ A univ :=
                        (outKernel_le F e i A _).trans (measure_mono (subset_univ _))
                      _ = (F i).σ A univ := by
                        change ((F i).σ A).map (PA A) univ = _
                        rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
                  exact (lt_of_le_of_lt (h1'.trans hA.2.1) ENNReal.ofReal_lt_top).ne
                have hfin_push : pushPAKernel (F i).σ A (outputCube n r) ≠ ⊤ := by
                  have h1' : pushPAKernel (F i).σ A (outputCube n r) ≤ (F i).σ A univ := by
                    calc
                      _ ≤ pushPAKernel (F i).σ A univ := measure_mono (subset_univ _)
                      _ = (F i).σ A univ := by
                        change ((F i).σ A).map (PA A) univ = _
                        rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
                  exact (lt_of_le_of_lt (h1'.trans hA.2.1) ENNReal.ofReal_lt_top).ne
                rw [← ENNReal.ofReal_toReal hfin_out, ← ENNReal.ofReal_toReal hfin_push,
                  ← ENNReal.ofReal_mul hδout.le]
                exact ENNReal.ofReal_le_ofReal hr_bad.le
              · rw [if_neg hr_bad, measure_empty]; exact bot_le
            _ = ENNReal.ofReal δ_out * ∑' r : Fin m → ℤ, pushPAKernel (F i).σ A (outputCube n r) :=
              ENNReal.tsum_mul_left
            _ ≤ ENNReal.ofReal δ_out * ENNReal.ofReal (M : ℝ) := by gcongr
            _ = ENNReal.ofReal (δ_out * (M : ℝ)) := (ENNReal.ofReal_mul hδout.le).symm
        calc
          ∫⁻ A, (F i).σ A {x | (A, x) ∈ eB3.1 i} ∂(F i).ξ
              ≤ ∫⁻ _A, ENNReal.ofReal (δ_out * (M : ℝ)) ∂(F i).ξ := lintegral_mono_ae hslice
          _ = ENNReal.ofReal (δ_out * (M : ℝ)) * (F i).ξ univ := lintegral_const _
          _ ≤ ENNReal.ofReal (δ_out * (M : ℝ)) * ENNReal.ofReal (M : ℝ) := by
            gcongr; exact (F i).hξ_mass
          _ = ENNReal.ofReal ((1 / 8) * weight F e) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; unfold δ_out; field_simp [hMp.ne']
      rw [weightAt_eq]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    change av (weightAt F eB3) ≤ (1 / 8) * weight F e
    rw [← av_const hN ((1 / 8) * weight F e)]
    exact av_mono hB3_at
  let eG : Events k m N :=
    ⟨fun i ↦ e.1 i \ (eB1.1 i ∪ (eB2.1 i ∪ eB3.1 i)),
     fun i ↦ (e.2 i).diff ((eB1.2 i).union ((eB2.2 i).union (eB3.2 i)))⟩
  have hG_mass : (1 / 2) * weight F e ≤ weight F eG := by
    have h1' := weight_union_le F e eG
      ⟨fun i ↦ eB1.1 i ∪ (eB2.1 i ∪ eB3.1 i), fun i ↦ (eB1.2 i).union ((eB2.2 i).union (eB3.2 i))⟩
      (fun i x hx ↦ by
        by_cases h : x ∈ eB1.1 i ∪ (eB2.1 i ∪ eB3.1 i)
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩)
    have h2' := weight_union_le F
      ⟨fun i ↦ eB1.1 i ∪ (eB2.1 i ∪ eB3.1 i), fun i ↦ (eB1.2 i).union ((eB2.2 i).union (eB3.2 i))⟩
      eB1 ⟨fun i ↦ eB2.1 i ∪ eB3.1 i, fun i ↦ (eB2.2 i).union (eB3.2 i)⟩
      (fun _ ↦ Subset.rfl)
    have h3' := weight_union_le F
      ⟨fun i ↦ eB2.1 i ∪ eB3.1 i, fun i ↦ (eB2.2 i).union (eB3.2 i)⟩ eB2 eB3
      (fun _ ↦ Subset.rfl)
    linarith
  let L_bad : ℝ := δ_in * δ_out * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η)
  have hL_bad : 0 ≤ L_bad := by unfold L_bad; positivity
  have hcell_lo : weight F eG * L_bad ≤ cellAv F e n := by
    apply cellAv_ge_of_subset F e eG (fun i ↦ diff_subset) n hL_bad
    intro i p hp
    have hp_e : p ∈ e.1 i := hp.1
    have hq_nb : spatialCell n p.2 ∈ nonbot := by
      by_contra hnot
      exact hp.2 (Or.inl ⟨hp_e, hnot⟩)
    have hpr_ge : δ_in * b (spatialCell n p.2) ≤
        (prior F e i (spatialCube n (spatialCell n p.2))).toReal := by
      by_contra hlt'
      push_neg at hlt'
      exact hp.2 (Or.inr (Or.inl ⟨hp_e, hq_nb, hlt'⟩))
    have hbin_le : ((F i).ξ.bind (F i).σ (spatialCube n (spatialCell n p.2))).toReal ≤
        b (spatialCell n p.2) := by
      have := hbins i (spatialCell n p.2)
      rw [if_pos hq_nb] at this
      exact this.2
    have hpr_ge' : δ_in * ((F i).ξ.bind (F i).σ (spatialCube n (spatialCell n p.2))).toReal ≤
        (prior F e i (spatialCube n (spatialCell n p.2))).toReal :=
      (mul_le_mul_of_nonneg_left hbin_le hδin.le).trans hpr_ge
    have hout_ge : δ_out * (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal ≤
        (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal := by
      by_contra hlt'
      push_neg at hlt'
      exact hp.2 (Or.inr (Or.inr ⟨hp_e, hlt'⟩))
    have hbad_p : dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) <
        ((F i).ξ.bind (F i).σ (spatialCube n (spatialCell n p.2))).toReal *
          (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal :=
      hbad i hp_e
    have hprod_ge : L_bad ≤
        (prior F e i (spatialCube n (spatialCell n p.2))).toReal *
          (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal := by
      calc
        L_bad = (δ_in * δ_out) * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) := rfl
        _ ≤ (δ_in * δ_out) *
              (((F i).ξ.bind (F i).σ (spatialCube n (spatialCell n p.2))).toReal *
                (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal) :=
          mul_le_mul_of_nonneg_left hbad_p.le (by positivity)
        _ = (δ_in * ((F i).ξ.bind (F i).σ (spatialCube n (spatialCell n p.2))).toReal) *
              (δ_out * (pushPAKernel (F i).σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal) := by
          ring
        _ ≤ _ := mul_le_mul hpr_ge' hout_ge (by positivity) ENNReal.toReal_nonneg
    calc
      ENNReal.ofReal L_bad
          ≤ ENNReal.ofReal ((prior F e i (spatialCube n (spatialCell n p.2))).toReal *
              (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal) :=
        ENNReal.ofReal_le_ofReal hprod_ge
      _ = ENNReal.ofReal (prior F e i (spatialCube n (spatialCell n p.2))).toReal *
            ENNReal.ofReal (outKernel F e i p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
      _ ≤ _ := mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  have hlow_n : (dy n ^ (-ρ)) ^ 4 * (weight F e * scaleCost ctx n n) ≤ cellAv F e n := by
    have hsc_n : scaleCost ctx n n = dy n ^ (ctx.s + (m : ℝ) + ctx.β) := by
      unfold scaleCost
      rw [envelope_diag, ← Real.rpow_add hr]
    have hpow4 : (dy n ^ (-ρ)) ^ 4 = dy n ^ (-(ctx.η / 4)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1; unfold ρ; ring
    have hw_sq : cfin ^ 2 * dy n ^ (2 * ctx.v) ≤ (weight F e) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hw_cfin 2
      rw [mul_pow, ← Real.rpow_natCast (dy n ^ ctx.v), ← Real.rpow_mul hr.le, mul_comm ctx.v] at this
      simpa using this
    have hbig7 : 256 * (M : ℝ) ^ 3 / cfin ^ 2 ≤ dy n ^ (-(3 * ctx.η / 4)) := hn7.le
    have hcoeff : dy n ^ (-(ctx.η / 4)) ≤
        (cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * dy n ^ (-ctx.η) := by
      have h1' := mul_le_mul_of_nonneg_left hbig7 (show 0 ≤ cfin ^ 2 / (256 * (M : ℝ) ^ 3) by positivity)
      have hcancel : (cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * (256 * (M : ℝ) ^ 3 / cfin ^ 2) = 1 := by
        field_simp [hcfin.ne', hMp.ne']
      rw [hcancel] at h1'
      have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hr.le (-(ctx.η / 4)))
      rw [one_mul, mul_assoc, ← Real.rpow_add hr] at h2'
      simpa [show -(3 * ctx.η / 4) + -(ctx.η / 4) = -ctx.η by ring] using h2'
    calc
      (dy n ^ (-ρ)) ^ 4 * (weight F e * scaleCost ctx n n)
          = dy n ^ (-(ctx.η / 4)) * (weight F e * dy n ^ (ctx.s + (m : ℝ) + ctx.β)) := by
        rw [hpow4, hsc_n]
      _ ≤ ((cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * dy n ^ (-ctx.η)) *
            (weight F e * dy n ^ (ctx.s + (m : ℝ) + ctx.β)) := by gcongr
      _ = ((cfin ^ 2 * dy n ^ (2 * ctx.v)) / (256 * (M : ℝ) ^ 3)) *
            (weight F e * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η)) := by
        have hadd : dy n ^ (2 * ctx.v) * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) =
            dy n ^ (-ctx.η) * dy n ^ (ctx.s + (m : ℝ) + ctx.β) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
        calc
          ((cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * dy n ^ (-ctx.η)) *
              (weight F e * dy n ^ (ctx.s + (m : ℝ) + ctx.β))
              = (cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * weight F e *
                  (dy n ^ (-ctx.η) * dy n ^ (ctx.s + (m : ℝ) + ctx.β)) := by ring
          _ = (cfin ^ 2 / (256 * (M : ℝ) ^ 3)) * weight F e *
                (dy n ^ (2 * ctx.v) * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η)) := by
            rw [hadd]
          _ = _ := by ring
      _ ≤ ((weight F e) ^ 2 / (256 * (M : ℝ) ^ 3)) *
            (weight F e * dy n ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η)) := by gcongr
      _ = ((1 / 2) * weight F e) * L_bad := by
        unfold L_bad δ_in δ_out
        field_simp [hMp.ne']
        ring
      _ ≤ weight F eG * L_bad := by gcongr
      _ ≤ cellAv F e n := hcell_lo
  exact ⟨hw_v1, hlow_n⟩

private lemma mesh_record_selection {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) {A : ℕ} (hA : 1 < A)
    {c : ℝ} (hc : 0 < c) (K : ℕ) :
    let ρ := ctx.η / 16
    ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ), D.card ≤ K → (∀ d ∈ D, d ≤ A * n) →
      ∀ (N : ℕ) (_ : 1 ≤ N)
        (_ : dy n ^ (-((A * (k + m) + 5 : ℕ) : ℝ)) ≤ (N : ℝ))
        (nonbot : Finset ((Fin k → ℤ) × (Fin m → ℤ)))
        (b : ((Fin k → ℤ) × (Fin m → ℤ)) → ℝ)
        (F : Batch ctx M N) (e₀ : Events k m N),
        (∀ q ∈ nonbot, 0 < b q) →
        (∑ q ∈ nonbot, b q ≤ 2 * (M : ℝ)) →
        (∀ i (q : (Fin k → ℤ) × (Fin m → ℤ)),
          if q ∈ nonbot then
            b q / 2 ≤ ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ∧
              ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ≤ b q
          else
            ((F i).ξ.bind (F i).σ (spatialCube n q)).toReal ≤
              dy n ^ ((k + m + 2 : ℕ) : ℝ)) →
        (∀ i, e₀.1 i ⊆ ctx.badProdEvent M (F i) n) →
        c * dy n ^ ctx.v ≤ weight F e₀ →
        ∃ e : Events k m N, Refines e e₀ ∧
          dy n ^ (ctx.v + 1) ≤ weight F e ∧
          (dy n ^ (-ρ)) ^ 4 * (weight F e * scaleCost ctx n n) ≤ cellAv F e n ∧
          ∀ d ∈ D, ∃ Q P : ℝ, Fits F e d Q P ∧
            weight F e * (Q * P) ≤
              dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d) := by
  classical
  let ρ := ctx.η / 16
  have hρ : 0 < ρ := div_pos ctx.hη0 (by norm_num)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let Cball : ℝ := (5 : ℝ) ^ (k + m) * (5 : ℝ) ^ m
  have hCball : 0 < Cball := by unfold Cball; positivity
  let Ckm : ℝ := (k + m + 1 : ℝ) ^ (k + m)
  have hCkm : 0 < Ckm := by unfold Ckm; positivity
  obtain ⟨S₁, hS₁⟩ := exists_nat_gt ((4 * ((A : ℝ) * (ctx.s + (m : ℝ)) + 3)) / ρ)
  let Ttot : ℕ := K * S₁
  let cfin : ℝ := (1 / 4 : ℝ) ^ Ttot * c
  have hcfin : 0 < cfin := by unfold cfin; positivity
  have h1 := eventually_large_inverse_power (a := ρ / 2) (by positivity)
    (show 0 < 4 * Cball by positivity)
  have h2 := eventually_large_inverse_power (a := 1) one_pos
    (show 0 < Cball * (M : ℝ) ^ 2 + 1 by positivity)
  have h3 := eventually_large_inverse_power (a := 2) (by norm_num)
    (show 0 < 2 * Cball * Ckm * (M : ℝ) ^ 2 + 1 by positivity)
  have hlow_ev := mesh_record_lower_bound ctx M hM hA hcfin
  filter_upwards [h1, h2, h3, hlow_ev] with n hn1 hn2 hn3 hlow_n_fn
  intro D hDcard hD N hN hNlow nonbot b F e₀ hb hbsum hbins hbad hmass₀
  have hr : 0 < dy n := dy_pos n
  have hr1 : dy n ≤ 1 := dy_le_one n
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let R : ℝ := dy n ^ (-ρ / 4)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr _
  have hR_ge1 : 1 ≤ R := by
    have hle : dy n ^ (ρ / 4) ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
    have : R = (dy n ^ (ρ / 4))⁻¹ := by
      unfold R
      rw [show -ρ / 4 = -(ρ / 4) by ring, Real.rpow_neg hr.le]
    rw [this]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hr _) |>.mpr hle
  -- Helper: any violating d ∈ D must have `a_exp d + b_exp d < S₁`
  have hlt_S1 : ∀ (d : ℕ) (a b_e : ℕ), d ≤ A * n →
      dy n ^ (-ρ) * scaleCost ctx n d <
        Cball * ((M : ℝ) * (R ^ a)⁻¹) * ((M : ℝ) * (R ^ b_e)⁻¹) →
      a + b_e < S₁ := by
    intro d a b_e hd hlt
    have hsc_lo : dy n ^ ((A : ℝ) * (ctx.s + (m : ℝ)) + 2) ≤ scaleCost ctx n d := by
      unfold scaleCost
      have hd_le : dy n ^ (A : ℝ) ≤ dy d := by
        rw [← dy_mul]
        exact dy_anti hd
      have h1' : dy n ^ ((A : ℝ) * (ctx.s + (m : ℝ))) ≤ dy d ^ (ctx.s + (m : ℝ)) := by
        rw [Real.rpow_mul hr.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hd_le (by linarith [ctx.hs0])
      have h2' : dy n ^ (2 : ℝ) ≤ envelope ctx.β (dy n) (dy d) :=
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 (beta_lt_two ctx).le).trans (le_max_right _ _)
      rw [Real.rpow_add hr]
      exact mul_le_mul h1' h2' (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (dy_pos d).le _)
    have hR_inv : ∀ t : ℕ, (R ^ t)⁻¹ = dy n ^ ((t : ℝ) * (ρ / 4)) := fun t ↦ by
      unfold R
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
      congr 1; ring
    have hmul_rhs :
        Cball * ((M : ℝ) * (R ^ a)⁻¹) * ((M : ℝ) * (R ^ b_e)⁻¹) =
          (Cball * (M : ℝ) ^ 2) * dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4)) := by
      rw [hR_inv a, hR_inv b_e]
      have hadd : dy n ^ ((a : ℝ) * (ρ / 4)) * dy n ^ ((b_e : ℝ) * (ρ / 4)) =
          dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4)) := by
        rw [← Real.rpow_add hr]; congr 1; push_cast; ring
      calc
        _ = (Cball * (M : ℝ) ^ 2) * (dy n ^ ((a : ℝ) * (ρ / 4)) * dy n ^ ((b_e : ℝ) * (ρ / 4))) := by ring
        _ = _ := by rw [hadd]
    have hrho_ge : 1 ≤ dy n ^ (-ρ) := by
      rw [Real.rpow_neg hr.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hr _) |>.mpr (Real.rpow_le_one hr.le hr1 hρ.le)
    have hC_lt : Cball * (M : ℝ) ^ 2 < dy n ^ (-(1 : ℝ)) := by linarith [hn2]
    have hchain : dy n ^ ((A : ℝ) * (ctx.s + (m : ℝ)) + 2) <
        dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4) - 1) := by
      calc
        dy n ^ ((A : ℝ) * (ctx.s + (m : ℝ)) + 2)
            ≤ scaleCost ctx n d := hsc_lo
        _ ≤ dy n ^ (-ρ) * scaleCost ctx n d := le_mul_of_one_le_left (scaleCost_pos ctx n d).le hrho_ge
        _ < (Cball * (M : ℝ) ^ 2) * dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4)) := by
          rwa [← hmul_rhs]
        _ < dy n ^ (-(1 : ℝ)) * dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4)) :=
          mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hr _)
        _ = dy n ^ (((a + b_e : ℕ) : ℝ) * (ρ / 4) - 1) := by
          rw [← Real.rpow_add hr]; congr 1; ring
    have hexp : ((a + b_e : ℕ) : ℝ) * (ρ / 4) - 1 < (A : ℝ) * (ctx.s + (m : ℝ)) + 2 := by
      by_contra hge
      push_neg at hge
      exact not_le_of_gt hchain (Real.rpow_le_rpow_of_exponent_ge hr hr1 hge)
    have hreal : ((a + b_e : ℕ) : ℝ) < (S₁ : ℝ) := by
      have h1' : ((a + b_e : ℕ) : ℝ) < (4 * ((A : ℝ) * (ctx.s + (m : ℝ)) + 3)) / ρ := by
        rw [lt_div_iff₀ hρ]; linarith
      exact lt_trans h1' hS₁
    exact_mod_cast hreal
  have hdescent : ∀ (fuel : ℕ) (e : Events k m N) (a_exp b_exp : ℕ → ℕ),
      Refines e e₀ →
      (∀ d ∈ D, ∀ i q, prior F e i (spatialCube d q) ≤
        ENNReal.ofReal ((M : ℝ) * (R ^ (a_exp d))⁻¹)) →
      (∀ d ∈ D, ∀ i, ∀ᵐ A ∂(F i).ξ, ∀ r, outKernel F e i A (outputCube d r) ≤
        ENNReal.ofReal ((M : ℝ) * (R ^ (b_exp d))⁻¹)) →
      (∀ d ∈ D, a_exp d + b_exp d ≤ S₁) →
      Ttot ≤ (∑ d ∈ D, (a_exp d + b_exp d)) + fuel →
      (1 / 4 : ℝ) ^ (∑ d ∈ D, (a_exp d + b_exp d)) * weight F e₀ ≤ weight F e →
      ∃ e' : Events k m N, Refines e' e₀ ∧
        (1 / 4 : ℝ) ^ Ttot * weight F e₀ ≤ weight F e' ∧
        ∀ d ∈ D, ∃ Q P : ℝ, Fits F e' d Q P ∧
          weight F e' * (Q * P) ≤
            dy n ^ (-ρ) * (cellAv F e' d + weight F e' * scaleCost ctx n d) := by
    intro fuel
    induction fuel with
    | zero =>
      intro e a_exp b_exp href hsp hout hcap hge hw
      have hsum_le : ∑ d ∈ D, (a_exp d + b_exp d) ≤ Ttot := by
        calc
          ∑ d ∈ D, (a_exp d + b_exp d) ≤ ∑ _d ∈ D, S₁ := Finset.sum_le_sum fun d hd ↦ hcap d hd
          _ = D.card * S₁ := by simp
          _ ≤ K * S₁ := Nat.mul_le_mul_right S₁ hDcard
      have hdone : ∀ d ∈ D,
          weight F e * (((5 : ℝ) ^ (k + m) * ((M : ℝ) * (R ^ (a_exp d))⁻¹)) *
            ((5 : ℝ) ^ m * ((M : ℝ) * (R ^ (b_exp d))⁻¹))) ≤
          dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d) := by
        intro d hd
        by_contra hviol
        push_neg at hviol
        have hw0 : 0 < weight F e :=
          lt_of_lt_of_le (mul_pos (by positivity)
            (lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hr _)) hmass₀)) hw
        have hcell0 : 0 ≤ cellAv F e d := av_nonneg fun _ ↦ ENNReal.toReal_nonneg
        have hbig : dy n ^ (-ρ) * scaleCost ctx n d <
            Cball * ((M : ℝ) * (R ^ (a_exp d))⁻¹) * ((M : ℝ) * (R ^ (b_exp d))⁻¹) := by
          have h1' : weight F e * (dy n ^ (-ρ) * scaleCost ctx n d) <
              weight F e * (Cball * ((M : ℝ) * (R ^ (a_exp d))⁻¹) * ((M : ℝ) * (R ^ (b_exp d))⁻¹)) := by
            calc
              weight F e * (dy n ^ (-ρ) * scaleCost ctx n d)
                  = dy n ^ (-ρ) * (weight F e * scaleCost ctx n d) := by ring
              _ ≤ dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d) := by
                gcongr; linarith
              _ < _ := by convert hviol using 1; unfold Cball; ring
          exact (mul_lt_mul_iff_right₀ hw0).mp h1'
        have hlt := hlt_S1 d (a_exp d) (b_exp d) (hD d hd) hbig
        have hstrict : ∑ d' ∈ D, (a_exp d' + b_exp d') < D.card * S₁ := by
          rw [show D.card * S₁ = ∑ _d' ∈ D, S₁ by simp]
          exact Finset.sum_lt_sum (fun d' hd' ↦ hcap d' hd') ⟨d, hd, hlt⟩
        have : D.card * S₁ ≤ Ttot := Nat.mul_le_mul_right S₁ hDcard
        omega
      refine ⟨e, href, ?_, fun d hd ↦ ⟨_, _, fits_of_cube_bounds F e d
        (by positivity) (by positivity) (hsp d hd) (hout d hd), hdone d hd⟩⟩
      have hpow : (1 / 4 : ℝ) ^ Ttot ≤ (1 / 4 : ℝ) ^ (∑ d ∈ D, (a_exp d + b_exp d)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
      exact (mul_le_mul_of_nonneg_right hpow (weight_nonneg F e₀)).trans hw
    | succ fuel ih =>
      intro e a_exp b_exp href hsp hout hcap hge hw
      by_cases hdone : ∀ d ∈ D,
          weight F e * (((5 : ℝ) ^ (k + m) * ((M : ℝ) * (R ^ (a_exp d))⁻¹)) *
            ((5 : ℝ) ^ m * ((M : ℝ) * (R ^ (b_exp d))⁻¹))) ≤
          dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d)
      · have hsum_le : ∑ d ∈ D, (a_exp d + b_exp d) ≤ Ttot := by
          calc
            ∑ d ∈ D, (a_exp d + b_exp d) ≤ ∑ _d ∈ D, S₁ := Finset.sum_le_sum fun d hd ↦ hcap d hd
            _ = D.card * S₁ := by simp
            _ ≤ K * S₁ := Nat.mul_le_mul_right S₁ hDcard
        refine ⟨e, href, ?_, fun d hd ↦ ⟨_, _, fits_of_cube_bounds F e d
          (by positivity) (by positivity) (hsp d hd) (hout d hd), hdone d hd⟩⟩
        have hpow : (1 / 4 : ℝ) ^ Ttot ≤ (1 / 4 : ℝ) ^ (∑ d ∈ D, (a_exp d + b_exp d)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
        exact (mul_le_mul_of_nonneg_right hpow (weight_nonneg F e₀)).trans hw
      · push_neg at hdone
        obtain ⟨d, hd, hviol⟩ := hdone
        let Q := (M : ℝ) * (R ^ (a_exp d))⁻¹
        let P := (M : ℝ) * (R ^ (b_exp d))⁻¹
        have hQ0 : 0 < Q := by unfold Q; positivity
        have hP0 : 0 < P := by unfold P; positivity
        have hw0 : 0 < weight F e :=
          lt_of_lt_of_le (mul_pos (by positivity)
            (lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hr _)) hmass₀)) hw
        have hcell0 : 0 ≤ cellAv F e d := av_nonneg fun _ ↦ ENNReal.toReal_nonneg
        have hbig : dy n ^ (-ρ) * scaleCost ctx n d < Cball * Q * P := by
          have h1' : weight F e * (dy n ^ (-ρ) * scaleCost ctx n d) <
              weight F e * (Cball * Q * P) := by
            calc
              weight F e * (dy n ^ (-ρ) * scaleCost ctx n d)
                  = dy n ^ (-ρ) * (weight F e * scaleCost ctx n d) := by ring
              _ ≤ dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d) := by
                gcongr; linarith
              _ < _ := by convert hviol using 1; unfold Cball Q P; ring
          exact (mul_lt_mul_iff_right₀ hw0).mp h1'
        have hlt := hlt_S1 d (a_exp d) (b_exp d) (hD d hd) hbig
        have hcell_lt : cellAv F e d < dy n ^ ρ * (weight F e * (Cball * Q * P)) := by
          have h1' : dy n ^ (-ρ) * cellAv F e d < weight F e * (Cball * Q * P) := by
            have hsc0 : 0 ≤ weight F e * scaleCost ctx n d :=
              mul_nonneg hw0.le (scaleCost_pos ctx n d).le
            calc
              dy n ^ (-ρ) * cellAv F e d
                  ≤ dy n ^ (-ρ) * (cellAv F e d + weight F e * scaleCost ctx n d) := by
                gcongr; linarith
              _ < _ := by convert hviol using 1; unfold Cball Q P; ring
          have h2' := mul_lt_mul_of_pos_left h1' (Real.rpow_pos_of_pos hr ρ)
          rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] at h2'
          exact h2'
        let TQ : ℝ := Q / (2 * R)
        let TP : ℝ := P / R
        have hTQ0 : 0 < TQ := by unfold TQ; positivity
        have hTP0 : 0 < TP := by unfold TP; positivity
        let eS : Events k m N :=
          ⟨fun i ↦ e.1 i ∩ {p | (prior F e i (spatialCube d (spatialCell d p.2))).toReal < TQ},
           fun i ↦ (e.2 i).inter (measurableSet_lowSpatial F e i d TQ)⟩
        let eO : Events k m N :=
          ⟨fun i ↦ e.1 i ∩ {p | (outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))).toReal < TP},
           fun i ↦ (e.2 i).inter (measurableSet_lowOut F e i d TP)⟩
        let eH : Events k m N :=
          ⟨fun i ↦ e.1 i \ (eS.1 i ∪ eO.1 i),
           fun i ↦ (e.2 i).diff ((eS.2 i).union (eO.2 i))⟩
        have hH_mass : weight F eH * (TQ * TP) ≤ cellAv F e d := by
          apply cellAv_ge_of_subset F e eH (fun i ↦ diff_subset) d (by positivity)
          intro i p hp
          have h1' : TQ ≤ (prior F e i (spatialCube d (spatialCell d p.2))).toReal := by
            by_contra hlt'
            push_neg at hlt'
            exact hp.2 (Or.inl ⟨hp.1, hlt'⟩)
          have h2' : TP ≤ (outKernel F e i p.1 (outputCube d (outputCell d (PA p.1 p.2)))).toReal := by
            by_contra hlt'
            push_neg at hlt'
            exact hp.2 (Or.inr ⟨hp.1, hlt'⟩)
          rw [ENNReal.ofReal_mul hTQ0.le]
          apply mul_le_mul'
          · exact (ENNReal.ofReal_le_ofReal h1').trans ENNReal.ofReal_toReal_le
          · exact (ENNReal.ofReal_le_ofReal h2').trans ENNReal.ofReal_toReal_le
        have hTQTP : TQ * TP = (Q * P) * dy n ^ (ρ / 2) / 2 := by
          unfold TQ TP R
          have hsq : (dy n ^ (-ρ / 4)) ^ 2 = dy n ^ (-(ρ / 2)) := by
            rw [sq, ← Real.rpow_add hr]; congr 1; ring
          have hinv : (dy n ^ (-(ρ / 2)))⁻¹ = dy n ^ (ρ / 2) := by
            rw [Real.rpow_neg hr.le, inv_inv]
          calc
            Q / (2 * dy n ^ (-ρ / 4)) * (P / dy n ^ (-ρ / 4))
                = (Q * P) * ((dy n ^ (-ρ / 4)) ^ 2)⁻¹ / 2 := by ring
            _ = _ := by rw [hsq, hinv]
        have hH_small : weight F eH ≤ (1 / 2) * weight F e := by
          have h1' : weight F eH * ((Q * P) * dy n ^ (ρ / 2) / 2) <
              dy n ^ ρ * (weight F e * (Cball * Q * P)) := by
            rw [← hTQTP]; exact lt_of_le_of_lt hH_mass hcell_lt
          have h2' : dy n ^ ρ = dy n ^ (ρ / 2) * dy n ^ (ρ / 2) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          have hpos_fac : 0 < (Q * P) * dy n ^ (ρ / 2) / 2 := by positivity
          have h3' : weight F eH < (2 * Cball * dy n ^ (ρ / 2)) * weight F e := by
            apply (mul_lt_mul_iff_left₀ hpos_fac).mp
            calc
              weight F eH * ((Q * P) * dy n ^ (ρ / 2) / 2)
                  < dy n ^ ρ * (weight F e * (Cball * Q * P)) := h1'
              _ = (2 * Cball * dy n ^ (ρ / 2)) * weight F e *
                    ((Q * P) * dy n ^ (ρ / 2) / 2) := by
                rw [h2']; ring
          have hcoeff : 2 * Cball * dy n ^ (ρ / 2) ≤ 1 / 2 := by
            have hinv : 4 * Cball < (dy n ^ (ρ / 2))⁻¹ := by
              simpa [Real.rpow_neg hr.le] using hn1
            have hmul := mul_lt_mul_of_pos_right hinv (Real.rpow_pos_of_pos hr (ρ / 2))
            rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr (ρ / 2)).ne'] at hmul
            linarith
          exact h3'.le.trans (mul_le_mul_of_nonneg_right hcoeff hw0.le)
        have hunion : weight F e ≤ weight F eH + (weight F eS + weight F eO) := by
          have h1' := weight_union_le F e eH
            ⟨fun i ↦ eS.1 i ∪ eO.1 i, fun i ↦ (eS.2 i).union (eO.2 i)⟩
            (fun i x hx ↦ by
              by_cases h : x ∈ eS.1 i ∪ eO.1 i
              · exact Or.inr h
              · exact Or.inl ⟨hx, h⟩)
          have h2' := weight_union_le F
            ⟨fun i ↦ eS.1 i ∪ eO.1 i, fun i ↦ (eS.2 i).union (eO.2 i)⟩ eS eO
            (fun _ ↦ Subset.rfl)
          linarith
        have hSO : (1 / 2) * weight F e ≤ weight F eS + weight F eO := by linarith
        rcases le_or_gt ((1 / 4) * weight F e) (weight F eO) with hO | hO
        · -- Step on output side: increment b_exp d
          let b_next : ℕ → ℕ := Function.update b_exp d (b_exp d + 1)
          have hsum_next : ∑ d' ∈ D, (a_exp d' + b_next d') =
              (∑ d' ∈ D, (a_exp d' + b_exp d')) + 1 := by
            rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ _ hd]
            have hrest : ∑ d' ∈ D.erase d, (a_exp d' + b_next d') =
                ∑ d' ∈ D.erase d, (a_exp d' + b_exp d') := by
              refine Finset.sum_congr rfl fun d' hd' ↦ ?_
              simp [b_next, (Finset.mem_erase.mp hd').1]
            rw [hrest]
            simp only [b_next, Function.update_self]
            omega
          have hsubO : Refines eO e := fun i ↦ inter_subset_left
          apply ih eO a_exp b_next (fun i ↦ (hsubO i).trans (href i))
          · intro d' hd' i q
            exact (prior_mono_events F hsubO i _).trans (hsp d' hd' i q)
          · intro d' hd' i
            by_cases hdd' : d' = d
            · subst hdd'
              have hPnext : TP = (M : ℝ) * (R ^ (b_next d'))⁻¹ := by
                simp only [TP, P, b_next, Function.update_self, pow_succ, mul_inv]
                ring
              rw [← hPnext]
              exact lowOut_cube_bound F e d' hTP0.le eO (fun _ ↦ rfl) i
            · have hb_eq : b_next d' = b_exp d' := by simp [b_next, hdd']
              rw [hb_eq]
              filter_upwards [hout d' hd' i] with A hA r
              exact (outKernel_mono_events F hsubO i A _).trans (hA r)
          · intro d' hd'
            by_cases hdd' : d' = d
            · subst hdd'; simp [b_next]; omega
            · simp [b_next, hdd']; exact hcap d' hd'
          · rw [hsum_next]; omega
          · rw [hsum_next, pow_succ, mul_assoc]
            calc
              (1 / 4 : ℝ) ^ (∑ d' ∈ D, (a_exp d' + b_exp d')) * ((1 / 4) * weight F e₀)
                  = (1 / 4) * ((1 / 4 : ℝ) ^ (∑ d' ∈ D, (a_exp d' + b_exp d')) * weight F e₀) := by ring
              _ ≤ (1 / 4) * weight F e := by gcongr
              _ ≤ weight F eO := hO
        · -- Step on spatial side: increment a_exp d
          have hS : (1 / 4) * weight F e ≤ weight F eS := by linarith
          let a_next : ℕ → ℕ := Function.update a_exp d (a_exp d + 1)
          have hsum_next : ∑ d' ∈ D, (a_next d' + b_exp d') =
              (∑ d' ∈ D, (a_exp d' + b_exp d')) + 1 := by
            rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ _ hd]
            have hrest : ∑ d' ∈ D.erase d, (a_next d' + b_exp d') =
                ∑ d' ∈ D.erase d, (a_exp d' + b_exp d') := by
              refine Finset.sum_congr rfl fun d' hd' ↦ ?_
              simp [a_next, (Finset.mem_erase.mp hd').1]
            rw [hrest]
            simp only [a_next, Function.update_self]
            omega
          have hsubS : Refines eS e := fun i ↦ inter_subset_left
          -- Verify `(1 / N) * (Ckm * M * dy d ^ ctx.s) ≤ TQ` so `TQ + (1/N)*B ≤ Q / R`!
          have hinc_le : (1 / (N : ℝ)) * (Ckm * (M : ℝ) * dy d ^ ctx.s) ≤ TQ := by
            have hP_leM : P ≤ (M : ℝ) := by
              unfold P
              have : (R ^ (b_exp d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR_ge1)
              exact mul_le_of_le_one_right hMp.le this
            have hQ_lo : dy n ^ (-ρ) * scaleCost ctx n d / (Cball * (M : ℝ)) ≤ Q := by
              rw [div_le_iff₀ (by positivity)]
              have h1' := hbig.le
              calc
                dy n ^ (-ρ) * scaleCost ctx n d ≤ Cball * Q * P := h1'
                _ ≤ Cball * Q * (M : ℝ) := mul_le_mul_of_nonneg_left hP_leM (by positivity)
                _ = Q * (Cball * (M : ℝ)) := by ring
            have hN_inv : 1 / (N : ℝ) ≤ dy n ^ ((A * (k + m) + 5 : ℕ) : ℝ) := by
              rw [div_le_iff₀ hNp]
              have h1' := mul_le_mul_of_nonneg_right hNlow (Real.rpow_nonneg hr.le ((A * (k + m) + 5 : ℕ) : ℝ))
              rw [mul_comm (N : ℝ), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero] at h1'
              exact h1'
            have hsc_d : dy d ^ ctx.s * dy n ^ ((A : ℝ) * (m : ℝ) + 2) ≤ scaleCost ctx n d := by
              unfold scaleCost
              have hdm : dy n ^ ((A : ℝ) * (m : ℝ)) ≤ dy d ^ (m : ℝ) := by
                rw [Real.rpow_mul hr.le, ← dy_mul]
                exact Real.rpow_le_rpow (dy_pos _).le (dy_anti (hD d hd)) (Nat.cast_nonneg m)
              have h2' : dy n ^ (2 : ℝ) ≤ envelope ctx.β (dy n) (dy d) :=
                (Real.rpow_le_rpow_of_exponent_ge hr hr1 (beta_lt_two ctx).le).trans (le_max_right _ _)
              calc
                dy d ^ ctx.s * dy n ^ ((A : ℝ) * (m : ℝ) + 2)
                    = (dy d ^ ctx.s * dy n ^ ((A : ℝ) * (m : ℝ))) * dy n ^ (2 : ℝ) := by
                  rw [Real.rpow_add hr]; ring
                _ ≤ (dy d ^ ctx.s * dy d ^ (m : ℝ)) * envelope ctx.β (dy n) (dy d) :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left hdm (Real.rpow_nonneg (dy_pos d).le _))
                    h2' (Real.rpow_nonneg hr.le _)
                    (mul_nonneg (Real.rpow_nonneg (dy_pos d).le _) (Real.rpow_nonneg (dy_pos d).le _))
                _ = dy d ^ (ctx.s + (m : ℝ)) * envelope ctx.β (dy n) (dy d) := by
                  rw [← Real.rpow_add (dy_pos d)]
            have hconst : (2 * Cball * Ckm * (M : ℝ) ^ 2) * dy n ^ (2 : ℝ) ≤ 1 := by
              have hlt' : 2 * Cball * Ckm * (M : ℝ) ^ 2 < (dy n ^ (2 : ℝ))⁻¹ := by
                have := hn3
                rw [Real.rpow_neg hr.le] at this
                linarith
              have hmul := mul_lt_mul_of_pos_right hlt' (Real.rpow_pos_of_pos hr (2 : ℝ))
              rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr (2 : ℝ)).ne'] at hmul
              exact hmul.le
            have hexp_gap : (A : ℝ) * (m : ℝ) + 4 ≤ ((A * (k + m) + 5 : ℕ) : ℝ) := by
              have hk1 : 1 ≤ k := ctx.hk
              have : A * m + 4 ≤ A * (k + m) + 5 := by
                have : A * 1 ≤ A * k := Nat.mul_le_mul_left A hk1
                nlinarith
              exact_mod_cast this
            have hpow_le : dy n ^ ((A * (k + m) + 5 : ℕ) : ℝ) ≤
                dy n ^ ((A : ℝ) * (m : ℝ) + 2) * dy n ^ (2 : ℝ) := by
              rw [← Real.rpow_add hr]
              exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
            have hR_le : R ≤ dy n ^ (-ρ) := by
              unfold R
              exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
            have hfactor : 1 ≤ dy n ^ (-ρ) / R := (one_le_div hR_pos).mpr hR_le
            calc
              (1 / (N : ℝ)) * (Ckm * (M : ℝ) * dy d ^ ctx.s)
                  ≤ (dy n ^ ((A : ℝ) * (m : ℝ) + 2) * dy n ^ (2 : ℝ)) *
                      (Ckm * (M : ℝ) * dy d ^ ctx.s) :=
                mul_le_mul_of_nonneg_right (hN_inv.trans hpow_le)
                  (mul_nonneg (mul_nonneg hCkm.le hMp.le) (Real.rpow_nonneg (dy_pos d).le _))
              _ = ((2 * Cball * Ckm * (M : ℝ) ^ 2) * dy n ^ (2 : ℝ)) *
                    (dy d ^ ctx.s * dy n ^ ((A : ℝ) * (m : ℝ) + 2) / (2 * Cball * (M : ℝ))) := by
                field_simp [hCball.ne', hMp.ne']
              _ ≤ 1 * (scaleCost ctx n d / (2 * Cball * (M : ℝ))) :=
                mul_le_mul hconst (div_le_div_of_nonneg_right hsc_d (by positivity))
                  (div_nonneg (mul_nonneg (Real.rpow_nonneg (dy_pos d).le _)
                    (Real.rpow_nonneg hr.le _)) (by positivity)) zero_le_one
              _ = scaleCost ctx n d / (2 * Cball * (M : ℝ)) := one_mul _
              _ ≤ (dy n ^ (-ρ) / R) * (scaleCost ctx n d / (2 * Cball * (M : ℝ))) :=
                le_mul_of_one_le_left (div_nonneg (scaleCost_pos ctx n d).le (by positivity)) hfactor
              _ = (dy n ^ (-ρ) * scaleCost ctx n d / (Cball * (M : ℝ))) / (2 * R) := by ring
              _ ≤ Q / (2 * R) := by gcongr
          apply ih eS a_next b_exp (fun i ↦ (hsubS i).trans (href i))
          · intro d' hd' i q
            by_cases hdd' : d' = d
            · subst hdd'
              have hQnext : TQ + TQ = (M : ℝ) * (R ^ (a_next d'))⁻¹ := by
                simp only [TQ, Q, a_next, Function.update_self, pow_succ, mul_inv]
                ring
              exact (lowSpatial_cube_bound F e d' hTQ0.le eS (fun _ ↦ rfl) i q).trans
                (ENNReal.ofReal_le_ofReal (by rw [← hQnext]; exact add_le_add le_rfl hinc_le))
            · have ha_eq : a_next d' = a_exp d' := by simp [a_next, hdd']
              rw [ha_eq]
              exact (prior_mono_events F hsubS i _).trans (hsp d' hd' i q)
          · intro d' hd' i
            filter_upwards [hout d' hd' i] with A hA r
            exact (outKernel_mono_events F hsubS i A _).trans (hA r)
          · intro d' hd'
            by_cases hdd' : d' = d
            · subst hdd'; simp [a_next]; omega
            · simp [a_next, hdd']; exact hcap d' hd'
          · rw [hsum_next]; omega
          · rw [hsum_next, pow_succ, mul_assoc]
            calc
              (1 / 4 : ℝ) ^ (∑ d' ∈ D, (a_exp d' + b_exp d')) * ((1 / 4) * weight F e₀)
                  = (1 / 4) * ((1 / 4 : ℝ) ^ (∑ d' ∈ D, (a_exp d' + b_exp d')) * weight F e₀) := by ring
              _ ≤ (1 / 4) * weight F e := by gcongr
              _ ≤ weight F eS := hS
  -- Run the finite descent from e₀ with a_exp = 0, b_exp = 0
  have hsp₀ : ∀ d ∈ D, ∀ i q, prior F e₀ i (spatialCube d q) ≤
      ENNReal.ofReal ((M : ℝ) * (R ^ 0)⁻¹) := by
    intro d _ i q
    simp only [pow_zero, inv_one, mul_one]
    exact (measure_mono (subset_univ _)).trans ((prior_univ F e₀ i).trans
      (ENNReal.ofReal_le_ofReal (by
        unfold weight
        rw [← av_const hN (M : ℝ)]
        apply av_mono
        intro j
        rw [weightAt_eq]
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((measure_mono (subset_univ (e₀.1 j))).trans (F j).hΓ_mass)
        rwa [ENNReal.toReal_ofReal hMp.le] at hle)))
  have hout₀ : ∀ d ∈ D, ∀ i, ∀ᵐ A ∂(F i).ξ, ∀ r,
      outKernel F e₀ i A (outputCube d r) ≤ ENNReal.ofReal ((M : ℝ) * (R ^ 0)⁻¹) := by
    intro d _ i
    simp only [pow_zero, inv_one, mul_one]
    filter_upwards [(F i).hσ_supp] with A hA r
    have hm : Measurable (PA A) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    calc
      outKernel F e₀ i A (outputCube d r)
          ≤ pushPAKernel (F i).σ A (outputCube d r) := outKernel_le F e₀ i A _
      _ ≤ pushPAKernel (F i).σ A univ := measure_mono (subset_univ _)
      _ = (F i).σ A univ := by
        change ((F i).σ A).map (PA A) univ = _
        rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
      _ ≤ ENNReal.ofReal (M : ℝ) := hA.2.1
  obtain ⟨e, href, hw_fin, hrec⟩ := hdescent Ttot e₀ (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ Subset.rfl) hsp₀ hout₀ (fun _ _ ↦ Nat.zero_le _)
    (by simp) (by simp)
  have hw_cfin : cfin * dy n ^ ctx.v ≤ weight F e := by
    calc
      cfin * dy n ^ ctx.v = (1 / 4 : ℝ) ^ Ttot * (c * dy n ^ ctx.v) := by unfold cfin; ring
      _ ≤ (1 / 4 : ℝ) ^ Ttot * weight F e₀ := by gcongr
      _ ≤ weight F e := hw_fin
  obtain ⟨hw_v1, hlow_n⟩ := hlow_n_fn N hN hNlow nonbot b F e hb hbsum hbins
    (fun i ↦ (href i).trans (hbad i)) hw_cfin
  exact ⟨e, href, hw_v1, hlow_n, hrec⟩

private lemma normalized_peak {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) {n A : ℕ}
    (hA : 1 < A) (hw : 0 < weight F e)
    {R : ℝ} (_hR : 1 ≤ R)
    (hlow : R ^ 4 * (weight F e * scaleCost ctx n n) ≤ cellAv F e n) :
    ∃ L : ℝ, R ^ 4 ≤ L ∧
      (∀ j ≤ A * n, cellAv F e j ≤ L * (weight F e * scaleCost ctx n j)) ∧
      ∃ j ≤ A * n, cellAv F e j = L * (weight F e * scaleCost ctx n j) := by
  classical
  let s := Finset.range (A * n + 1)
  let f : ℕ → ℝ := fun j ↦ cellAv F e j / (weight F e * scaleCost ctx n j)
  have hna : n ≤ A * n := by
    calc
      n = 1 * n := by simp
      _ ≤ A * n := Nat.mul_le_mul_right _ (by omega)
  have hn : n ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s f ⟨n, hn⟩
  have hp (d : ℕ) : 0 < weight F e * scaleCost ctx n d :=
    mul_pos hw (scaleCost_pos ctx n d)
  refine ⟨f j, ?_, ?_, j, ?_, ?_⟩
  · exact ((le_div_iff₀ (hp n)).mpr hlow).trans (hmax n hn)
  · intro d hd
    exact (div_le_iff₀ (hp d)).mp (hmax d (Finset.mem_range.mpr (by omega)))
  · have := Finset.mem_range.mp hj
    omega
  · unfold f
    rw [div_mul_cancel₀ _ (hp j).ne']

private lemma peak_to_products {m k M N : ℕ} {ctx : Sec4ChartCtx m k}
    (F : Batch ctx M N) (e : Events k m N) {n A : ℕ}
    {D : Finset ℕ} {R L : ℝ}
    (hw : 0 < weight F e) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hD : ∀ d ∈ D, d ≤ A * n)
    (hmesh : ∀ j ≤ A * n, ∃ d ∈ D, d ≤ j ∧
      scaleCost ctx n d ≤ R * scaleCost ctx n j)
    (hrec : ∀ d ∈ D, ∃ Q P : ℝ, Fits F e d Q P ∧
      weight F e * (Q * P) ≤ R * (cellAv F e d + weight F e * scaleCost ctx n d))
    (hpeak : ∀ j ≤ A * n, cellAv F e j ≤ L * (weight F e * scaleCost ctx n j)) :
    ∀ j ≤ A * n, ∃ Q P : ℝ, Fits F e j Q P ∧
      Q * P ≤ (R * Real.sqrt (2 * L)) ^ 2 * scaleCost ctx n j := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  intro j hj
  obtain ⟨d, hd, hdj, hcost⟩ := hmesh j hj
  obtain ⟨Q, P, hfit, hprod⟩ := hrec d hd
  have hp := hpeak d (hD d hd)
  have hd0 := scaleCost_pos ctx n d
  have hj0 := scaleCost_pos ctx n j
  have hwd := mul_pos hw hd0
  have hwd' : weight F e * scaleCost ctx n d ≤ L * (weight F e * scaleCost ctx n d) :=
    le_mul_of_one_le_left hwd.le hL
  refine ⟨Q, P, fits_mono_depth hfit hdj, ?_⟩
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ R * (cellAv F e d + weight F e * scaleCost ctx n d) := hprod
    _ ≤ R * (L * (weight F e * scaleCost ctx n d) +
        L * (weight F e * scaleCost ctx n d)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hwd') hR0.le
    _ = (R * 2 * L * weight F e) * scaleCost ctx n d := by ring
    _ ≤ (R * 2 * L * weight F e) * (R * scaleCost ctx n j) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = weight F e * ((R * Real.sqrt (2 * L)) ^ 2 * scaleCost ctx n j) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

private lemma peak_contradiction {C R L : ℝ}
    (hC : 0 < C) (hR : 2 * C + 1 < R) (hL : R ^ 4 ≤ L)
    (hup : L ≤ C * (R * Real.sqrt (2 * L))) : False := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsq := pow_le_pow_left₀ hL0.le hup 2
  have hsq' : L * L ≤ (2 * C ^ 2 * R ^ 2) * L := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq]
  have hupper := (mul_le_mul_iff_left₀ hL0).mp hsq'
  have hrr : R ^ 2 * R ^ 2 ≤ 2 * C ^ 2 * R ^ 2 := by
    calc
      _ = R ^ 4 := by ring
      _ ≤ L := hL
      _ ≤ _ := hupper
  have hsmall := (mul_le_mul_iff_left₀ (show 0 < R ^ 2 by positivity)).mp hrr
  nlinarith [sq_nonneg C, mul_pos hC hR0]

private lemma no_failure_eventually {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ¬ ctx.UniversalFailsAt M n := by
  obtain ⟨A, hA, hAγ, c, hc, n₀, hcommon⟩ :=
    ctx.sec4_common_scale_and_ordered_trace M hM
  obtain ⟨C, hC, hanalytic⟩ := analytic_estimate ctx M hM hA hAγ
  let ρ := ctx.η / 16
  have hρ : 0 < ρ := div_pos ctx.hη0 (by norm_num)
  obtain ⟨K, hmesh⟩ := exists_mesh ctx A hρ
  have hselect := mesh_record_selection ctx M hM hA hc K
  have hlarge := eventually_large_inverse_power hρ
    (show 0 < 2 * C + 1 by positivity)
  filter_upwards [eventually_ge_atTop n₀, hmesh, hselect, hlarge] with
    n hn hgrid hsel hbig
  intro hfail
  obtain ⟨D, hcard, hD, hcover⟩ := hgrid
  obtain ⟨N, hN, hNlow, nonbot, b, F, E₀, hE₀, hb, hbsum, hbins,
    hbad, hmass, htrace⟩ := hcommon n hn hfail
  let e₀ : Events k m N := ⟨E₀, hE₀⟩
  have hmass' : c * dy n ^ ctx.v ≤ weight F e₀ := hmass
  obtain ⟨e, he, hw, hlow, hrecords⟩ :=
    hsel D hcard hD N hN hNlow nonbot b F e₀ hb hbsum hbins hbad hmass'
  have ht : av (traceAt F e) ≤
      dy n ^ ctx.β * weight F e + dy n ^ (ctx.β + ctx.v + 1) :=
    htrace e.1 e.2 he
  let R := dy n ^ (-ρ)
  have hbig' : 2 * C + 1 < R := hbig
  have hR : 1 ≤ R := by linarith
  have hr := dy_pos n
  have hw0 : 0 < weight F e := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hw
  obtain ⟨L, hL, hpeak, j, hj, heq⟩ :=
    normalized_peak F e hA hw0 hR hlow
  have hL1 : 1 ≤ L :=
    (one_le_pow₀ hR).trans hL
  have hprod := peak_to_products F e hw0 hR hL1 hD hcover hrecords hpeak
  have hsqrt : 1 ≤ Real.sqrt (2 * L) := by
    have hl : 0 ≤ 2 * L := by linarith
    have hs := Real.sq_sqrt hl
    have hs0 := Real.sqrt_nonneg (2 * L)
    nlinarith
  have hH : 1 ≤ R * Real.sqrt (2 * L) := one_le_mul_of_one_le_of_one_le hR hsqrt
  have hbound := hanalytic n N hN F e (R * Real.sqrt (2 * L)) hH hw ht hprod j
  rw [heq] at hbound
  have hpos := mul_pos hw0 (scaleCost_pos ctx n j)
  exact peak_contradiction hC hbig' hL ((mul_le_mul_iff_left₀ hpos).mp hbound)

private lemma comparison_of_not_failure {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M n : ℕ) (hn : ¬ ctx.UniversalFailsAt M n) :
    ∃ U : Set (Mat k m × Z k m),
      MeasurableSet U ∧ ctx.R_fixed ⊆ U ∧ U ⊆ ctx.Z_borel ∧
      ∀ fam : ctx.FamilyWithBound M U,
        jointSpatialMeasure fam.ξ fam.σ (ctx.badProdEvent M fam n) <
          ENNReal.ofReal (((2 : ℝ) ^ (-(n : ℤ))) ^ ctx.η) := by
  classical
  by_contra h
  apply hn
  intro U hU hR hZ
  by_contra h'
  apply h
  refine ⟨U, hU, hR, hZ, ?_⟩
  intro fam
  exact lt_of_not_ge fun hge ↦ h' ⟨fam, hge⟩

/-- **Equation `(4.3)` (`eq:universal`)**: for every integer `M ≥ 1`, there exists `j_r_min` such
that for every `j_r ≥ j_r_min` (`r = 2^{-j_r}`), there is a Borel set `U` between `R_fixed` and
`Z_borel` on which EVERY `FamilyWithBound ctx M U` satisfies
`Γ {q_r p_r > r^{s + m + β - 2v - η}} < r^η`. -/
theorem sec4_universal_comparison {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ j_r_min : ℕ, ∀ j_r ≥ j_r_min,
      ∃ U : Set (Mat k m × Z k m),
        MeasurableSet U ∧ ctx.R_fixed ⊆ U ∧ U ⊆ ctx.Z_borel ∧
        ∀ fam : ctx.FamilyWithBound M U,
          jointSpatialMeasure fam.ξ fam.σ (ctx.badProdEvent M fam j_r) <
            ENNReal.ofReal (((2 : ℝ) ^ (-(j_r : ℤ))) ^ ctx.η) := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (no_failure_eventually ctx M hM)
  exact ⟨j₀, fun j hj ↦ comparison_of_not_failure ctx M j (hj₀ j hj)⟩

end Sec4ChartCtx
end SparseCovers
