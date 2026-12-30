-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec2Inverse

/-!
# Section 2: Sheared box estimates, approximate moments, and induction step (`Sec2Moments`)

Combines `Sec2Minor` and `Sec2Inverse` with `hBand.sheared_box_sq` (`(2.6)`), affine-slice
Cramer interpolation `(2.7)`, backward multinomial iteration and shell counting `(2.8)`, and
three-range band summation to derive a contradiction and prove `CutoffGain ctx i` for all
`0 ≤ i < α`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

set_option maxHeartbeats 1600000

private def momentSide (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

private theorem momentSide_pos (j : ℕ) : 0 < momentSide j := by
  unfold momentSide
  positivity

private theorem momentSide_antitone : Antitone momentSide := by
  intro i j hij
  simp only [momentSide, zpow_neg, zpow_natCast, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

private theorem momentSide_le_one (j : ℕ) : momentSide j ≤ 1 := by
  have h := momentSide_antitone (Nat.zero_le j)
  simpa [momentSide] using h

private theorem momentSide_succ (j : ℕ) :
    momentSide (j + 1) = momentSide j / 2 := by
  simp only [momentSide, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev,
    div_eq_mul_inv]
  ring

private def momentCubes {m k : ℕ} (ctx : Sec2Data m k) (r : ℕ) :
    Finset (Fin k → ℤ) :=
  ((Classical.choose_spec
    (outputCell_closedBall_card_le (m := k) ctx.hR_s)).2 r).1.toFinset

private theorem mem_momentCubes {m k : ℕ} (ctx : Sec2Data m k) (r : ℕ)
    (Q : Fin k → ℤ) :
    Q ∈ momentCubes ctx r ↔
      Q ∈ horizCell r '' Metric.closedBall (0 : E k) ctx.R_s := by
  unfold momentCubes
  rw [Set.Finite.mem_toFinset]
  rfl

private theorem momentCubes_card {m k : ℕ} (ctx : Sec2Data m k) :
    ∃ C > 0, ∀ r : ℕ, ((momentCubes ctx r).card : ℝ) ≤
      C * (momentSide r) ^ (-(k : ℝ)) := by
  let h := outputCell_closedBall_card_le (m := k) ctx.hR_s
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, fun r ↦ ?_⟩
  have hr := ((Classical.choose_spec h).2 r).2
  unfold momentCubes momentSide
  rw [Set.ncard_eq_toFinset_card _ ((Classical.choose_spec h).2 r).1] at hr
  exact hr

private theorem moment_subseq_gain {m k d : ℕ} (ctx : Sec2Data m k)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) (hd : ctx.CutoffGain d) :
    (ctx.subseq sub hsub).CutoffGain d := by
  obtain ⟨c, hc, he⟩ := hd
  exact ⟨c, hc, hsub.tendsto_atTop.eventually he⟩

private theorem moment_subpower_lt {m k : ℕ} (ctx : Sec2Data m k)
    {F L : ℕ → ℝ} (hF : IsSubpower ctx.ℓ F)
    (hL : IsInvSubpower ctx.ℓ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in atTop, F q * (ctx.ℓ q) ^ δ < L q := by
  have he : 0 < δ / 3 := by positivity
  filter_upwards [hF (δ / 3) he, hL (δ / 3) he,
    ctx.hℓ_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with q hFq hLq hq
  have hx := (ctx.hℓ_pos q).1
  calc
    F q * (ctx.ℓ q) ^ δ
        ≤ (ctx.ℓ q) ^ (-(δ / 3)) * (ctx.ℓ q) ^ δ :=
          mul_le_mul_of_nonneg_right hFq (Real.rpow_nonneg hx.le _)
    _ = (ctx.ℓ q) ^ (-(δ / 3) + δ) := (Real.rpow_add hx _ _).symm
    _ < (ctx.ℓ q) ^ (δ / 3) :=
      Real.rpow_lt_rpow_of_exponent_gt hx hq (by linarith)
    _ ≤ L q := hLq

private theorem moment_subpower_absorb {m k : ℕ} (ctx : Sec2Data m k)
    {F : ℕ → ℝ} (hF : IsSubpower ctx.ℓ F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in atTop, F q * (ctx.ℓ q) ^ δ ≤ 1 := by
  filter_upwards [hF δ hδ] with q hq
  have hx := (ctx.hℓ_pos q).1
  calc
    F q * (ctx.ℓ q) ^ δ
        ≤ (ctx.ℓ q) ^ (-δ) * (ctx.ℓ q) ^ δ :=
          mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hx.le _)
    _ = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private theorem moment_jMax_subpower {m k : ℕ} (ctx : Sec2Data m k) :
    IsSubpower ctx.ℓ (fun q ↦ ((ctx.jMax q + 1 : ℕ) : ℝ)) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := ctx.ha
  have hconst := IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero (ctx.a / Real.log 2)
  have hprod := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall (fun q ↦
      show 0 ≤ 1 + |Real.log (ctx.ℓ q)| by positivity))
    (Eventually.of_forall (fun _ ↦
      show 0 ≤ ctx.a / Real.log 2 by positivity))
    (IsSubpower.log_abs ctx.hℓ_pos ctx.hℓ_zero) hconst
  refine IsSubpower.mono
    (IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero hprod
      (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero 1)) ?_
  refine Eventually.of_forall fun q ↦ ?_
  have hx := (ctx.hℓ_pos q).1
  have hj := (ctx.jMax_spec q (ctx.jMax q)).mp le_rfl
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx ctx.a) hj
  rw [Real.log_rpow hx, Real.log_zpow] at hl
  push_cast at hl
  have haux : (ctx.jMax q : ℝ) * Real.log 2 ≤
      (1 + |Real.log (ctx.ℓ q)|) * ctx.a := by
    have habs := neg_le_abs (Real.log (ctx.ℓ q))
    have hm := mul_le_mul_of_nonneg_left habs ha.le
    nlinarith
  have hbound : (ctx.jMax q : ℝ) ≤
      (1 + |Real.log (ctx.ℓ q)|) * (ctx.a / Real.log 2) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ htwo).mpr haux
  push_cast
  exact add_le_add_left hbound 1

private theorem moment_choose_exponents {k : ℕ} {c κ g d : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hg : 0 < g) (hd : 0 < d) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < c / 2 ∧
      ((k : ℝ) + 1) * ρ < κ / 2 ∧
      (k : ℝ) * ρ < c / 2 * g ∧
      0 < δ ∧ 3 * δ ≤ ρ * g ∧ 3 * δ ≤ c / 2 * g ∧
      2 * δ ≤ ρ / 2 * d := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hp : 0 < min (c / 2)
      (min ((κ / 2) / ((k : ℝ) + 1))
        ((c / 2 * g) / ((k : ℝ) + 1))) := by
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between hp
  obtain ⟨hρc, hρκg⟩ := lt_min_iff.mp hρ'
  obtain ⟨hρκ, hρg⟩ := lt_min_iff.mp hρκg
  have hρκ' := (lt_div_iff₀ hk).mp hρκ
  have hρg' := (lt_div_iff₀ hk).mp hρg
  have hp' : 0 < min (ρ * g / 3)
      (min (c / 2 * g / 3) (ρ / 2 * d / 2)) := by
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hp'
  obtain ⟨hδg, hδcd⟩ := lt_min_iff.mp hδ'
  obtain ⟨hδc, hδd⟩ := lt_min_iff.mp hδcd
  exact ⟨ρ, δ, hρ, hρc, by nlinarith, by nlinarith,
    hδ, by linarith, by linarith, by linarith⟩

private theorem moment_choose_levels {m k : ℕ} (ctx : Sec2Data m k)
    {ρ : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ ctx.a) :
    ∃ r : ℕ → ℕ,
      (∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q)) ∧
      (∀ q, momentSide (r q) ≤ 2 * (ctx.ℓ q) ^ ρ) ∧
      (∀ q, r q ≤ ctx.jMax q) ∧
      (∀ᶠ q in atTop, momentSide (r q) ≤ (ctx.ℓ q) ^ (ρ / 2)) := by
  let aux : Sec2Data m k :=
    { ctx with
      a := ρ
      ha := hρ
      h_fin := fun q j hj ↦
        ctx.h_fin q j ((Real.rpow_le_rpow_of_exponent_ge
          (ctx.hℓ_pos q).1 (ctx.hℓ_pos q).2 hρa).trans hj) }
  let r := aux.jMax
  have hlo : ∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q) := fun q ↦
    (aux.jMax_spec q (r q)).mp le_rfl
  have hhi : ∀ q, momentSide (r q) ≤ 2 * (ctx.ℓ q) ^ ρ := by
    intro q
    have hnext : momentSide (r q + 1) < (ctx.ℓ q) ^ ρ := by
      apply lt_of_not_ge
      intro hn
      exact (Nat.not_succ_le_self (r q)) ((aux.jMax_spec q (r q + 1)).mpr hn)
    rw [momentSide_succ] at hnext
    linarith
  refine ⟨r, hlo, hhi, ?_, ?_⟩
  · intro q
    exact (ctx.jMax_spec q (r q)).mpr
      ((Real.rpow_le_rpow_of_exponent_ge
        (ctx.hℓ_pos q).1 (ctx.hℓ_pos q).2 hρa).trans (hlo q))
  · have hhalf : 0 < ρ / 2 := by positivity
    filter_upwards [(IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero 2) (ρ / 2) hhalf]
      with q hq
    have hx := (ctx.hℓ_pos q).1
    calc
      momentSide (r q) ≤ 2 * (ctx.ℓ q) ^ ρ := hhi q
      _ ≤ (ctx.ℓ q) ^ (-(ρ / 2)) * (ctx.ℓ q) ^ ρ :=
        mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hx.le _)
      _ = (ctx.ℓ q) ^ (ρ / 2) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring

private def momentFactor (h : ℕ) (x c : ℝ) (r j : ℕ) : ℝ :=
  if x ^ (c / 2) ≤ momentSide j then momentSide r ^ (h : ℝ) else 1

private theorem momentFactor_pos (h : ℕ) (x c : ℝ) (r j : ℕ) :
    0 < momentFactor h x c r j := by
  unfold momentFactor
  split
  · exact Real.rpow_pos_of_pos (momentSide_pos r) _
  · exact zero_lt_one

private theorem moment_three_powers {x δ : ℝ} (hx : 0 < x) :
    (x ^ δ) ^ 3 = x ^ (3 * δ) := by
  rw [show (3 : ℝ) * δ = δ + δ + δ by ring,
    Real.rpow_add hx, Real.rpow_add hx]
  ring

private theorem moment_two_powers {x δ : ℝ} (hx : 0 < x) :
    (x ^ δ) ^ 2 = x ^ (2 * δ) := by
  rw [show (2 : ℝ) * δ = δ + δ by ring, Real.rpow_add hx]
  ring

private theorem moment_factor_estimate {h r j : ℕ} {x c ρ δ g : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1)
    (hrj : r ≤ j) (hlo : x ^ ρ ≤ momentSide r)
    (hhi : momentSide r ≤ x ^ (ρ / 2))
    (hg : 0 < g) (hδg : 3 * δ ≤ ρ * g)
    (hδc : ρ * (h : ℝ) + 3 * δ ≤ c * g) :
    momentFactor h x c r j * momentSide j ^ (2 * g) ≤
      momentSide r ^ (h : ℝ) * (x ^ δ) ^ 3 := by
  have hr := momentSide_pos r
  have ht := momentSide_pos j
  have hg2 : 0 ≤ 2 * g := by positivity
  rw [moment_three_powers hx]
  unfold momentFactor
  split
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    calc
      momentSide j ^ (2 * g)
          ≤ (x ^ (ρ / 2)) ^ (2 * g) :=
            Real.rpow_le_rpow ht.le ((momentSide_antitone hrj).trans hhi) hg2
      _ = x ^ (ρ * g) := by
        rw [← Real.rpow_mul hx.le]
        congr 1
        ring
      _ ≤ x ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hδg
  · rename_i hsmall
    rw [one_mul]
    calc
      momentSide j ^ (2 * g)
          ≤ (x ^ (c / 2)) ^ (2 * g) :=
            Real.rpow_le_rpow ht.le (le_of_not_ge hsmall) hg2
      _ = x ^ (c * g) := by
        rw [← Real.rpow_mul hx.le]
        congr 1
        ring
      _ ≤ x ^ (ρ * (h : ℝ) + 3 * δ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 hδc
      _ = (x ^ ρ) ^ (h : ℝ) * x ^ (3 * δ) := by
        rw [Real.rpow_add hx, Real.rpow_mul hx.le]
      _ ≤ momentSide r ^ (h : ℝ) * x ^ (3 * δ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hlo (Nat.cast_nonneg _))
          (Real.rpow_nonneg hx.le _)

private theorem moment_coarse_power {h r : ℕ} {x ρ δ e : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1)
    (hhi : momentSide r ≤ x ^ (ρ / 2))
    (he : 0 < e - (h : ℝ))
    (hδ : 2 * δ ≤ ρ / 2 * (e - (h : ℝ))) :
    momentSide r ^ e ≤ momentSide r ^ (h : ℝ) * (x ^ δ) ^ 2 := by
  have hr := momentSide_pos r
  calc
    momentSide r ^ e =
        momentSide r ^ (h : ℝ) * momentSide r ^ (e - (h : ℝ)) := by
          rw [← Real.rpow_add hr, add_sub_cancel]
    _ ≤ momentSide r ^ (h : ℝ) * (x ^ δ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
      calc
        momentSide r ^ (e - (h : ℝ))
            ≤ (x ^ (ρ / 2)) ^ (e - (h : ℝ)) :=
              Real.rpow_le_rpow hr.le hhi he.le
        _ = x ^ (ρ / 2 * (e - (h : ℝ))) := (Real.rpow_mul hx.le _ _).symm
        _ ≤ x ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hδ
        _ = (x ^ δ) ^ 2 := (moment_two_powers hx).symm

private def momentBand {m k : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (r j : ℕ)
    (wt : (Fin k → ℤ) → E k → ℝ) (Q : Fin k → ℤ) (p : Mat k m × E m) : ℝ :=
  iterPartialU b
    (dyadicBand ctx.part j (ctx.μ q) (Set.indicator (horizCube r Q) (wt Q))) p

private def momentEnergy {m k : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (r j : ℕ)
    (wt : (Fin k → ℤ) → E k → ℝ) (p : Mat k m × E m) : ℝ :=
  ∑ Q ∈ momentCubes ctx r, (momentBand ctx q b r j wt Q p) ^ 2

private def momentBoxControl {m k : ℕ} (ctx : Sec2Data m k)
    (h : ℕ) (c : ℝ) (S : ℕ → Set (Mat k m × E m)) : Prop :=
  ∃ A : ℕ → ℝ, IsSubpower ctx.ℓ A ∧ (∀ q, 0 ≤ A q) ∧
    ∀ᶠ q in atTop, ∀ r j : ℕ, r ≤ j → j ≤ ctx.jMax q →
      ∀ Q ∈ momentCubes ctx r, ∀ (A₀ : Mat k m) (v₀ : E m),
        ctx.Λ q (S q ∩ {p | ‖p.1 - A₀‖ ≤ momentSide j / momentSide r ∧
          ‖p.2 + Matrix.toEuclideanLin p.1 (horizCenter r Q) - v₀‖ ≤ momentSide j}) ≤
        ENNReal.ofReal
          (A q * momentFactor h (ctx.ℓ q) c r j *
            momentSide j ^ (ctx.B_out - (m : ℝ) - ctx.θ) *
            ((momentSide j / momentSide r) ^ (m * k) * momentSide j ^ m))

private theorem moment_finite_cover {X ι : Type} [MeasurableSpace X]
    [Fintype ι] (μ : Measure X) (s : Set X) (U : ι → Set X)
    (hcov : s ⊆ ⋃ a, U a) {B : ℝ}
    (hB : ∀ a, μ (U a) ≤ ENNReal.ofReal B) :
    μ s ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * B) := by
  classical
  calc
    μ s ≤ μ (⋃ a, U a) := measure_mono hcov
    _ ≤ ∑' a, μ (U a) := measure_iUnion_le _
    _ = ∑ a, μ (U a) := tsum_fintype _
    _ ≤ ∑ _a : ι, ENNReal.ofReal B :=
      Finset.sum_le_sum fun a _ ↦ hB a
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * B) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem moment_grid {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (s : Set X) (f : X → ι → ℝ)
    {H t B : ℝ} (ht : 0 < t) (htH : t ≤ H) (hB : 0 ≤ B)
    (hf : ∀ p ∈ s, ∀ a, |f p a| ≤ H)
    (hcell : ∀ u : Set X, u ⊆ s →
      (∀ p ∈ u, ∀ p' ∈ u, ∀ a, |f p' a - f p a| ≤ t) →
      μ u ≤ ENNReal.ofReal B) :
    μ s ≤ ENNReal.ofReal ((3 * (H / t)) ^ Fintype.card ι * B) := by
  classical
  let n := ⌊2 * H / t⌋₊ + 1
  let code : ℝ → Fin n := fun x ↦
    if h : ⌊(x + H) / t⌋₊ < n then ⟨⌊(x + H) / t⌋₊, h⟩
    else ⟨0, Nat.succ_pos _⟩
  have hcode : ∀ x : ℝ, |x| ≤ H →
      ((code x).val : ℝ) ≤ (x + H) / t ∧
      (x + H) / t < ((code x).val : ℝ) + 1 := by
    intro x hx
    obtain ⟨hxl, hxu⟩ := abs_le.mp hx
    have hn : ⌊(x + H) / t⌋₊ < n :=
      Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith : x + H ≤ 2 * H) ht.le))
    simp only [code, dif_pos hn]
    exact ⟨Nat.floor_le (div_nonneg (by linarith) ht.le), Nat.lt_floor_add_one _⟩
  let U : (ι → Fin n) → Set X := fun a ↦
    {p ∈ s | ∀ i, code (f p i) = a i}
  have hcov : s ⊆ ⋃ a, U a := by
    intro p hp
    exact mem_iUnion.mpr ⟨fun i ↦ code (f p i), hp, fun _ ↦ rfl⟩
  have hU : ∀ a, μ (U a) ≤ ENNReal.ofReal B := by
    intro a
    refine hcell (U a) (fun _ hp ↦ hp.1) ?_
    intro p hp p' hp' i
    have h1 := hcode (f p i) (hf p hp.1 i)
    have h2 := hcode (f p' i) (hf p' hp'.1 i)
    rw [hp.2 i] at h1
    rw [hp'.2 i] at h2
    have h11 := (le_div_iff₀ ht).mp h1.1
    have h12 := (div_lt_iff₀ ht).mp h1.2
    have h21 := (le_div_iff₀ ht).mp h2.1
    have h22 := (div_lt_iff₀ ht).mp h2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hH : 0 < H := ht.trans_le htH
  have hn : (n : ℝ) ≤ 3 * (H / t) := by
    have hfloor := Nat.floor_le (by positivity : 0 ≤ 2 * H / t)
    have hone := (one_le_div ht).mpr htH
    unfold n
    push_cast
    rw [mul_div_assoc] at hfloor ⊢
    linarith
  refine (moment_finite_cover μ s U hcov hU).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) hB

private theorem moment_coord_le {n : ℕ} (x : E n) (a : Fin n) :
    |x a| ≤ ‖x‖ := by
  have hsum : ‖x a‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ a)
  rw [← Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖)]
  exact hsum

private theorem moment_norm_le {n : ℕ} (x : E n) {t : ℝ}
    (ht : 0 ≤ t) (hx : ∀ i, |x i| ≤ t) :
    ‖x‖ ≤ ((n : ℝ) + 1) * t := by
  have hsum : (∑ i, ‖x i‖ ^ 2) ≤ (n : ℝ) * t ^ 2 := by
    calc
      (∑ i, ‖x i‖ ^ 2) ≤ ∑ _i : Fin n, t ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
      _ = (n : ℝ) * t ^ 2 := by simp [nsmul_eq_mul]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hsum.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (n : ℝ)] : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2)
    (sq_nonneg _)

private theorem moment_mat_le {m k : ℕ} (A : Mat k m) {t : ℝ} (ht : 0 ≤ t) :
    ‖A‖ ≤ t ↔ ∀ a i, |A a i| ≤ t := by
  have aux (f : Fin m → Fin k → ℝ) :
      ‖f‖ ≤ t ↔ ∀ a i, |f a i| ≤ t := by
    simp only [pi_norm_le_iff_of_nonneg ht, Real.norm_eq_abs]
  exact aux A

private theorem moment_center_le {m k : ℕ} (ctx : Sec2Data m k)
    (r : ℕ) (Q : Fin k → ℤ) (hQ : Q ∈ momentCubes ctx r) (i : Fin k) :
    |horizCenter r Q i| ≤ ctx.R_s + 1 := by
  obtain ⟨y, hy, rfl⟩ := (mem_momentCubes ctx r Q).mp hQ
  have hyn : ‖y‖ ≤ ctx.R_s := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hyi := abs_le.mp ((moment_coord_le y i).trans hyn)
  have hpow : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  have hf := Int.floor_le ((2 : ℝ) ^ r * y i)
  have hg := Int.lt_floor_add_one ((2 : ℝ) ^ r * y i)
  change |((⌊(2 : ℝ) ^ r * y i⌋ : ℤ) + (1 : ℝ) / 2) *
    (2 : ℝ) ^ (-(r : ℤ))| ≤ _
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hyi.1 hp.le]
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hyi.2 hp.le]

private theorem moment_joint_meas_le {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (s : Set (Mat k m × E m)) (hs : MeasurableSet s) (f : Mat k m → ℝ≥0∞)
    (hf : ∀ᵐ A ∂(ctx.ξ q), (ctx.ν q A).map (Prod.mk A) s ≤ f A) :
    ctx.Λ q s ≤ ∫⁻ A, f A ∂(ctx.ξ q) := by
  classical
  let B := ENNReal.ofReal (ctx.M_ν q)
  let bad := {A : Mat k m | ¬ ctx.ν q A univ ≤ B}
  have hbad : ctx.ξ q bad = 0 := by
    have hmass : ∀ᵐ A ∂(ctx.ξ q), ctx.ν q A univ ≤ B :=
      (ctx.h_supp q).2.2.2.2.2.mono fun _ h ↦ h.2
    exact ae_iff.mp hmass
  let U := (toMeasurable (ctx.ξ q) bad)ᶜ
  have hU : MeasurableSet U := (measurableSet_toMeasurable _ _).compl
  have hUae : ∀ᵐ A ∂(ctx.ξ q), A ∈ U := by
    apply ae_iff.mpr
    change ctx.ξ q Uᶜ = 0
    unfold U
    rw [compl_compl, measure_toMeasurable, hbad]
  have hm (κ : ProbabilityTheory.Kernel (Mat k m) (E m)) :
      Measurable (fun A ↦ κ A) := by
    rcases κ with ⟨g, hg⟩
    exact hg
  let ν' : ProbabilityTheory.Kernel (Mat k m) (E m) :=
    ⟨U.indicator (fun A ↦ ctx.ν q A), (hm (ctx.ν q)).indicator hU⟩
  have hν' : ∀ A ∈ U, ν' A = ctx.ν q A := by
    intro A hA
    exact Set.indicator_of_mem hA _
  haveI : ProbabilityTheory.IsFiniteKernel ν' := by
    refine ⟨B, ENNReal.ofReal_lt_top, fun A ↦ ?_⟩
    by_cases hA : A ∈ U
    · rw [hν' A hA]
      by_contra hn
      exact hA (subset_toMeasurable (ctx.ξ q) bad hn)
    · change (U.indicator (fun A ↦ ctx.ν q A) A) univ ≤ B
      rw [Set.indicator_of_notMem hA]
      simp
  have he : ctx.Λ q = jointOutputMeasure (ctx.ξ q) ν' := by
    unfold Sec2Data.Λ jointOutputMeasure Measure.bind
    apply congrArg Measure.join
    apply Measure.map_congr
    filter_upwards [hUae] with A hA
    rw [hν' A hA]
  rw [he, jointOutputMeasure_apply _ _ hs]
  apply lintegral_mono_ae
  filter_upwards [hUae, hf] with A hA ha
  rw [hν' A hA]
  rw [Measure.map_apply measurable_prodMk_left hs] at ha
  exact ha

private theorem moment_joint_small {m k : ℕ} (ctx : Sec2Data m k)
    (q j : ℕ) (hj : j ≤ ctx.jMax q)
    (s : Set (Mat k m × E m))
    (hd : ∀ p ∈ s, ∀ p' ∈ s, dist p' p ≤ momentSide j) :
    ctx.Λ q s ≤ ENNReal.ofReal
      (ctx.C_ξ q * ctx.C_ν q *
        momentSide j ^ ((m : ℝ) * k - ctx.θ + ctx.B_out)) := by
  rcases s.eq_empty_or_nonempty with hs | ⟨p, hp⟩
  · simp [hs]
  let t := momentSide j
  have ht : 0 < t := momentSide_pos j
  let U := toMeasurable (ctx.ξ q) (Metric.closedBall p.1 t)
  let V := Metric.closedBall p.2 t
  let B := ENNReal.ofReal (ctx.C_ν q * t ^ ctx.B_out)
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hV : MeasurableSet V := Metric.isClosed_closedBall.measurableSet
  have hsu : s ⊆ Prod.fst ⁻¹' U := by
    intro p' hp'
    apply subset_toMeasurable _ _
    exact (le_max_left _ _).trans (show max (dist p'.1 p.1) (dist p'.2 p.2) ≤ t from
      hd p hp p' hp')
  have hsv : s ⊆ Prod.snd ⁻¹' V := by
    intro p' hp'
    exact (le_max_right _ _).trans (show max (dist p'.1 p.1) (dist p'.2 p.2) ≤ t from
      hd p hp p' hp')
  have hξ := (ctx.h_supp q).2.2.2.2.1 t ht (momentSide_le_one j) p.1
  have hν := (ctx.h_fin q j ((ctx.jMax_spec q j).mp hj)).2
  have hCξ := (ctx.h_nn q).2.2.2.2.1
  have hCν := (ctx.h_nn q).2.2.2.2.2.2.2
  calc
    ctx.Λ q s ≤ ∫⁻ A, U.indicator (fun _ ↦ B) A ∂(ctx.ξ q) := by
      have hrect : s ⊆ (Prod.fst ⁻¹' U) ∩ (Prod.snd ⁻¹' V) :=
        subset_inter hsu hsv
      refine (measure_mono hrect).trans ?_
      apply moment_joint_meas_le ctx q _
        ((measurable_fst hU).inter (measurable_snd hV))
      filter_upwards [hν] with A hA
      by_cases ha : A ∈ U
      · rw [Set.indicator_of_mem ha]
        refine (measure_mono inter_subset_right).trans ?_
        rw [Measure.map_apply measurable_prodMk_left (measurable_snd hV)]
        exact hA p.2
      · rw [Set.indicator_of_notMem ha]
        refine (measure_mono inter_subset_left).trans ?_
        rw [Measure.map_apply measurable_prodMk_left (measurable_fst hU)]
        have hempty : Prod.mk A ⁻¹' (Prod.fst ⁻¹' U : Set (Mat k m × E m)) = ∅ := by
          ext u
          simp [ha]
        rw [hempty, measure_empty]
    _ = B * ctx.ξ q (Metric.closedBall p.1 t) := by
      rw [lintegral_indicator hU, lintegral_const, Measure.restrict_apply_univ]
      exact congrArg (B * ·) (measure_toMeasurable (μ := ctx.ξ q)
        (Metric.closedBall p.1 t))
    _ ≤ B * ENNReal.ofReal (ctx.C_ξ q * t ^ ((m : ℝ) * k - ctx.θ)) :=
      mul_le_mul_right hξ _
    _ = ENNReal.ofReal (ctx.C_ξ q * ctx.C_ν q *
        momentSide j ^ ((m : ℝ) * k - ctx.θ + ctx.B_out)) := by
      unfold B
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ctx.C_ν q * t ^ ctx.B_out)]
      change ENNReal.ofReal _ =
        ENNReal.ofReal (ctx.C_ξ q * ctx.C_ν q * t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out))
      rw [Real.rpow_add ht]
      congr 1
      ring

private theorem moment_joint_large {m k : ℕ} (ctx : Sec2Data m k)
    (q j : ℕ) (hj : j ≤ ctx.jMax q)
    (s : Set (Mat k m × E m)) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ p ∈ s, ∀ p' ∈ s, dist p' p ≤ D * momentSide j) :
    ctx.Λ q s ≤ ENNReal.ofReal
      ((3 * (D * ((m : ℝ) + 1))) ^ (m + m * k) *
        (ctx.C_ξ q * ctx.C_ν q *
          momentSide j ^ ((m : ℝ) * k - ctx.θ + ctx.B_out))) := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨p₀, hp₀⟩
  · simp [hs]
  let t := momentSide j
  let a := t / ((m : ℝ) + 1)
  have ht : 0 < t := momentSide_pos j
  have ha : 0 < a := by unfold a; positivity
  have hat : a ≤ t := div_le_self ht.le (by simp)
  have hatD : a ≤ D * t := hat.trans (le_mul_of_one_le_left ht.le hD)
  let I := Fin m ⊕ (Fin m × Fin k)
  let f : Mat k m × E m → I → ℝ := fun p ↦
    Sum.elim (fun b ↦ p.2 b - p₀.2 b)
      (fun z ↦ p.1 z.1 z.2 - p₀.1 z.1 z.2)
  have hf : ∀ p ∈ s, ∀ i, |f p i| ≤ D * t := by
    intro p hp i
    have hb : max (dist p.1 p₀.1) (dist p.2 p₀.2) ≤ D * t := hd p₀ hp₀ p hp
    rw [dist_eq_norm, dist_eq_norm] at hb
    rcases i with b | ⟨b, l⟩
    · exact (moment_coord_le (p.2 - p₀.2) b).trans (le_of_max_le_right hb)
    · exact (moment_mat_le _ (ha.le.trans hatD)).mp (le_of_max_le_left hb) b l
  have hCξ := (ctx.h_nn q).2.2.2.2.1
  have hCν := (ctx.h_nn q).2.2.2.2.2.2.2
  let B := ctx.C_ξ q * ctx.C_ν q * t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out)
  have hB : 0 ≤ B := by unfold B; positivity
  have hcell : ∀ u : Set (Mat k m × E m), u ⊆ s →
      (∀ p ∈ u, ∀ p' ∈ u, ∀ i, |f p' i - f p i| ≤ a) →
      ctx.Λ q u ≤ ENNReal.ofReal B := by
    intro u _ hu
    apply moment_joint_small ctx q j hj
    intro p hp p' hp'
    change max (dist p'.1 p.1) (dist p'.2 p.2) ≤ t
    rw [dist_eq_norm, dist_eq_norm]
    apply max_le
    · apply (moment_mat_le _ ht.le).mpr
      intro b l
      have hh := hu p hp p' hp' (Sum.inr (b, l))
      change |p'.1 b l - p₀.1 b l - (p.1 b l - p₀.1 b l)| ≤ a at hh
      rw [sub_sub_sub_cancel_right] at hh
      exact hh.trans hat
    · have hh : ∀ b, |(p'.2 - p.2) b| ≤ a := by
        intro b
        have hi := hu p hp p' hp' (Sum.inl b)
        change |p'.2 b - p₀.2 b - (p.2 b - p₀.2 b)| ≤ a at hi
        rw [sub_sub_sub_cancel_right] at hi
        exact hi
      refine (moment_norm_le _ ha.le hh).trans ?_
      unfold a
      rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hg := moment_grid (ctx.Λ q) s f ha hatD hB hf hcell
  have heq : D * t / a = D * ((m : ℝ) + 1) := by
    unfold a
    field_simp
  simpa only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    heq, B, t] using hg

private theorem moment_sheared_row {m k : ℕ} {p p' : Mat k m × E m}
    {y v : E k} {u : E m} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hy : ∀ i, |y i| ≤ B)
    (hp : ‖p.2 + Matrix.toEuclideanLin p.1 y - u‖ ≤ t)
    (hp' : ‖p'.2 + Matrix.toEuclideanLin p'.1 y - u‖ ≤ t)
    (a : Fin m) (hA : ∀ i, |p'.1 a i - p.1 a i| ≤ t) :
    |p'.2 a - p.2 a| ≤ (2 + (k : ℝ) * B) * t := by
  have h1 := (moment_coord_le _ a).trans hp
  have h2 := (moment_coord_le _ a).trans hp'
  change |p.2 a + (∑ i, p.1 a i * y i) - u a| ≤ t at h1
  change |p'.2 a + (∑ i, p'.1 a i * y i) - u a| ≤ t at h2
  have hs : |(∑ i, p'.1 a i * y i) - ∑ i, p.1 a i * y i| ≤
      (k : ℝ) * (t * B) := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i, (p'.1 a i * y i - p.1 a i * y i)| ≤
          ∑ i, |p'.1 a i * y i - p.1 a i * y i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, t * B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hA i) (hy i) (abs_nonneg _) ht
      _ = (k : ℝ) * (t * B) := by simp [nsmul_eq_mul]
  obtain ⟨h11, h12⟩ := abs_le.mp h1
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem moment_retained_le {m k h : ℕ}
    (coord : Fin m) (cols : Fin h ↪ Fin k)
    {p p' : Mat k m × E m} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ a, a ≠ coord → |p'.2 a - p.2 a| ≤ t)
    (hA : ∀ a i, ¬ (a = coord ∧ ∃ d, cols d = i) →
      |p'.1 a i - p.1 a i| ≤ t) :
    retainedDistNN coord cols p p' ≤ t := by
  classical
  let T : ℝ≥0 := ⟨t, ht⟩
  change retainedDistNN coord cols p p' ≤ (T : ℝ)
  unfold retainedDistNN
  apply max_le
  · apply NNReal.coe_le_coe.mpr
    refine Finset.sup_le fun a _ ↦ ?_
    split
    · exact bot_le
    · rename_i ha
      apply NNReal.coe_le_coe.mp
      change ‖p'.2 a - p.2 a‖ ≤ t
      simpa only [Real.norm_eq_abs] using hu a ha
  · apply NNReal.coe_le_coe.mpr
    refine Finset.sup_le fun z _ ↦ ?_
    split
    · exact bot_le
    · rename_i hz
      apply NNReal.coe_le_coe.mp
      change ‖p'.1 z.1 z.2 - p.1 z.1 z.2‖ ≤ t
      simpa only [Real.norm_eq_abs] using hA z.1 z.2 hz

private theorem moment_box_algebra {m k d : ℕ} {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hd : d ≤ m * k)
    (A B θ : ℝ) :
    A * (R⁻¹ ^ (m * k - d)) * t ^ ((m : ℝ) * k - θ + B) =
      A * R ^ (d : ℝ) * t ^ (B - (m : ℝ) - θ) *
        ((t / R) ^ (m * k) * t ^ m) := by
  have he : t ^ ((m : ℝ) * k - θ + B) =
      t ^ (B - (m : ℝ) - θ) * (t ^ (m * k) * t ^ m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    push_cast
    congr 1
    ring
  have hRpow : R ^ (m * k) = R ^ d * R ^ (m * k - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [he, Real.rpow_natCast, div_pow, hRpow, inv_pow]
  field_simp

private theorem moment_box_control {m k h : ℕ} (ctx : Sec2Data m k)
    (coord : Fin m) (cols : Fin h ↪ Fin k) (hh : h ≤ k)
    (c : ℝ) (hc : 0 < c) (hca : c < ctx.a)
    (S : ℕ → Set (Mat k m × E m)) (hS : ∀ q, MeasurableSet (S q))
    (N : ℕ → ℕ) (piece : (q : ℕ) → Fin (N q) → Set (Mat k m × E m))
    (hpiece : ∀ q idx, MeasurableSet (piece q idx))
    (M : ℕ → ℝ) (hN : IsSubpower ctx.ℓ (fun q ↦ (N q : ℝ)))
    (hM : IsSubpower ctx.ℓ M) (hM1 : ∀ q, 1 ≤ M q)
    (hcover : ∀ᶠ q in atTop, S q ⊆ ⋃ idx, piece q idx)
    (hinv : ∀ᶠ q in atTop, ∀ idx (p p' : Mat k m × E m),
      p ∈ S q ∩ piece q idx → p' ∈ S q ∩ piece q idx →
      dist p' p ≤ 2 * M q * (retainedDistNN coord cols p p' + (ctx.ℓ q) ^ c)) :
    momentBoxControl ctx h c S := by
  classical
  let L := 2 + (k : ℝ) * (ctx.R_s + 1)
  let D := fun q ↦ 2 * M q * (((m : ℝ) + 1) * L + 1)
  let W := fun q ↦ 3 * (D q * ((m : ℝ) + 1))
  let A := fun q ↦ (N q : ℝ) * 3 ^ (m * k) *
    (W q ^ (m + m * k) * (ctx.C_ξ q * ctx.C_ν q))
  have hRs := ctx.hR_s
  have hL : 1 ≤ L := by
    unfold L
    have : 0 ≤ (k : ℝ) * (ctx.R_s + 1) := by positivity
    linarith
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hD : ∀ q, 1 ≤ D q := by
    intro q
    have h1 : 1 ≤ 2 * M q := by linarith [hM1 q]
    have h2 : 1 ≤ ((m : ℝ) + 1) * L + 1 := by
      have : 0 ≤ ((m : ℝ) + 1) * L := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hW : ∀ q, 0 ≤ W q := by
    intro q
    have := zero_le_one.trans (hD q)
    unfold W
    positivity
  have hξ : ∀ q, 0 ≤ ctx.C_ξ q := fun q ↦ (ctx.h_nn q).2.2.2.2.1
  have hν : ∀ q, 0 ≤ ctx.C_ν q := fun q ↦ (ctx.h_nn q).2.2.2.2.2.2.2
  have hA0 : ∀ q, 0 ≤ A q := by
    intro q
    have := hW q
    have := hξ q
    have := hν q
    unfold A
    positivity
  have hWsub : IsSubpower ctx.ℓ W := by
    let K := 3 * (2 * (((m : ℝ) + 1) * L + 1) * ((m : ℝ) + 1))
    have hK : 0 ≤ K := by unfold K; positivity
    have he : W = fun q ↦ K * M q := by
      funext q
      unfold W D K
      ring
    rw [he]
    exact IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ hK)
      (Eventually.of_forall fun q ↦ zero_le_one.trans (hM1 q))
      (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero K) hM
  have hWpow : IsSubpower ctx.ℓ (fun q ↦ W q ^ (m + m * k)) := by
    have hm := ctx.hm
    have hp : 0 < ((m + m * k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m + m * k by omega)
    simpa only [Real.rpow_natCast] using
      IsSubpower.rpow ctx.hℓ_pos hp (Eventually.of_forall hW) hWsub
  have hprod := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall hξ) (Eventually.of_forall hν)
    ctx.h_sub.2.2.2.2.1 ctx.h_sub.2.2.2.2.2.2.2
  have hprod' := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall fun q ↦ pow_nonneg (hW q) (m + m * k))
    (Eventually.of_forall fun q ↦ mul_nonneg (hξ q) (hν q)) hWpow hprod
  have hN' := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall fun q ↦ Nat.cast_nonneg (N q))
    (Eventually.of_forall fun _ ↦
      show 0 ≤ (3 : ℝ) ^ (m * k) by positivity)
    hN (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero ((3 : ℝ) ^ (m * k)))
  have hAsub : IsSubpower ctx.ℓ A :=
    IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun q ↦ mul_nonneg (Nat.cast_nonneg (N q))
        (by positivity : 0 ≤ (3 : ℝ) ^ (m * k)))
      (Eventually.of_forall fun q ↦ mul_nonneg
        (pow_nonneg (hW q) (m + m * k)) (mul_nonneg (hξ q) (hν q)))
      hN' hprod'
  refine ⟨A, hAsub, hA0, ?_⟩
  filter_upwards [hcover, hinv] with q hcov hi
  intro r j hrj hj Q hQ A₀ v₀
  let t := momentSide j
  let R := momentSide r
  let y := horizCenter r Q
  let H := t / R
  let X := S q ∩ {p : Mat k m × E m |
    ‖p.1 - A₀‖ ≤ H ∧ ‖p.2 + Matrix.toEuclideanLin p.1 y - v₀‖ ≤ t}
  let E₀ := (Finset.univ : Finset (Fin h)).image (fun d ↦ (coord, cols d))
  let E : Finset (Fin m × Fin k) :=
    if (ctx.ℓ q) ^ (c / 2) ≤ t then E₀ else ∅
  let J := (Finset.univ : Finset (Fin m × Fin k)) \ E
  have ht : 0 < t := momentSide_pos j
  have hR : 0 < R := momentSide_pos r
  have htH : t ≤ H := by
    apply (le_div_iff₀ hR).mpr
    exact mul_le_of_le_one_right ht.le (momentSide_le_one r)
  have hH : 0 ≤ H := ht.le.trans htH
  have hE₀ : E₀.card = h := by
    have hinj : Function.Injective (fun d : Fin h ↦ (coord, cols d)) := by
      intro a b hab
      exact cols.injective (congrArg Prod.snd hab)
    simp only [E₀, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hE : E.card ≤ m * k := by
    have := Finset.card_le_univ E
    simpa only [Fintype.card_prod, Fintype.card_fin] using this
  have hJ : Fintype.card ↥J = m * k - E.card := by
    simp only [J, Fintype.card_coe, Finset.card_sdiff_of_subset
      (Finset.subset_univ E), Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hfactor : momentFactor h (ctx.ℓ q) c r j = R ^ (E.card : ℝ) := by
    change (if (ctx.ℓ q) ^ (c / 2) ≤ t then R ^ (h : ℝ) else 1) = _
    by_cases he : (ctx.ℓ q) ^ (c / 2) ≤ t
    · simp only [E, if_pos he, hE₀]
    · simp [E, he]
  let f : Mat k m × SparseCovers.E m → ↥J → ℝ := fun p z ↦
    p.1 z.val.1 z.val.2 - A₀ z.val.1 z.val.2
  let B := W q ^ (m + m * k) *
    (ctx.C_ξ q * ctx.C_ν q * t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out))
  have hB : 0 ≤ B := by
    have := hW q
    have := hξ q
    have := hν q
    unfold B
    positivity
  let U := fun a : Fin (N q) ↦ X ∩ piece q a
  have hX : X ⊆ ⋃ a, U a := by
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov hp.1)
    exact mem_iUnion.mpr ⟨a, hp, ha⟩
  have hU : ∀ a, ctx.Λ q (U a) ≤
      ENNReal.ofReal ((3 * (H / t)) ^ Fintype.card ↥J * B) := by
    intro a
    refine moment_grid (ctx.Λ q) (U a) f ht htH hB ?_ ?_
    · intro p hp z
      exact (moment_mat_le _ hH).mp hp.1.2.1 z.val.1 z.val.2
    intro u hu hgrid
    apply moment_joint_large ctx q j hj u (hD q)
    intro p hp p' hp'
    have hpu := hu hp
    have hp'u := hu hp'
    have hentries : ∀ b i, (b, i) ∉ E → |p'.1 b i - p.1 b i| ≤ t := by
      intro b i hbi
      let z : ↥J := ⟨(b, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbi⟩⟩
      have hz := hgrid p hp p' hp' z
      change |p'.1 b i - A₀ b i - (p.1 b i - A₀ b i)| ≤ t at hz
      rwa [sub_sub_sub_cancel_right] at hz
    have hrow : ∀ b, (∀ i, (b, i) ∉ E) →
        |p'.2 b - p.2 b| ≤ L * t := by
      intro b hb
      exact moment_sheared_row (p := p) (p' := p') (y := y) (v := y)
        (u := v₀) ht.le (by positivity : 0 ≤ ctx.R_s + 1)
        (moment_center_le ctx r Q hQ) hpu.1.2.2 hp'u.1.2.2 b
        (fun i ↦ hentries b i (hb i))
    have htL : t ≤ L * t := le_mul_of_one_le_left ht.le hL
    have hLm : L * t ≤ ((m : ℝ) + 1) * L * t := by
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hL0 (by simp)) ht.le
    have hM0 := zero_le_one.trans (hM1 q)
    by_cases he : (ctx.ℓ q) ^ (c / 2) ≤ t
    · have hdel : ∀ b i, (b, i) ∈ E → b = coord ∧ ∃ d, cols d = i := by
        intro b i hbi
        rw [show E = E₀ from if_pos he] at hbi
        obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hbi
        exact ⟨(congrArg Prod.fst hd).symm, d, congrArg Prod.snd hd⟩
      have hret : retainedDistNN coord cols p p' ≤ L * t := by
        refine moment_retained_le coord cols (mul_nonneg hL0 ht.le) ?_ ?_
        · intro b hb
          exact hrow b fun i hi' ↦ hb (hdel b i hi').1
        · intro b i hbi
          exact (hentries b i (fun hz ↦ hbi (hdel b i hz))).trans htL
      have herr : (ctx.ℓ q) ^ c ≤ t := by
        have hx := (ctx.hℓ_pos q).1
        have hsq : (ctx.ℓ q) ^ c = ((ctx.ℓ q) ^ (c / 2)) ^ 2 := by
          rw [moment_two_powers hx, show 2 * (c / 2) = c by ring]
        rw [hsq]
        exact (pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) he 2).trans
          (by nlinarith [momentSide_le_one j, show t ≤ 1 from momentSide_le_one j])
      calc
        dist p' p ≤ 2 * M q *
            (retainedDistNN coord cols p p' + (ctx.ℓ q) ^ c) :=
          hi a p p' ⟨hpu.1.1, hpu.2⟩ ⟨hp'u.1.1, hp'u.2⟩
        _ ≤ 2 * M q * (((m : ℝ) + 1) * L * t + t) :=
          mul_le_mul_of_nonneg_left (add_le_add (hret.trans hLm) herr) (by positivity)
        _ = D q * momentSide j := by unfold D t; ring
    · have hnone : ∀ b i, (b, i) ∉ E := by simp [E, he]
      have hmat : ‖p'.1 - p.1‖ ≤ t :=
        (moment_mat_le _ ht.le).mpr fun b i ↦ hentries b i (hnone b i)
      have hout := moment_norm_le (p'.2 - p.2) (mul_nonneg hL0 ht.le)
        (fun b ↦ hrow b (hnone b))
      have hm1 : 1 ≤ 2 * M q := by linarith [hM1 q]
      have hbig : ((m : ℝ) + 1) * L ≤ D q := by
        unfold D
        exact (le_add_of_nonneg_right zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm1)
      change max (dist p'.1 p.1) (dist p'.2 p.2) ≤ D q * t
      rw [dist_eq_norm, dist_eq_norm]
      refine max_le (hmat.trans (le_mul_of_one_le_left ht.le (hD q))) ?_
      rw [← mul_assoc] at hout
      exact hout.trans (mul_le_mul_of_nonneg_right hbig ht.le)
  refine (moment_finite_cover (ctx.Λ q) X U hX hU).trans ?_
  rw [Fintype.card_fin, hJ, hfactor]
  have hratio : H / t = R⁻¹ := by unfold H; field_simp
  rw [hratio, mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have h3 : (3 : ℝ) ^ (m * k - E.card) ≤ 3 ^ (m * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  calc
    (N q : ℝ) * (3 ^ (m * k - E.card) * R⁻¹ ^ (m * k - E.card) * B)
        ≤ (N q : ℝ) * (3 ^ (m * k) * R⁻¹ ^ (m * k - E.card) * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (by positivity)) hB) (Nat.cast_nonneg _)
    _ = A q * R⁻¹ ^ (m * k - E.card) *
        t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out) := by
      unfold A B
      ring
    _ = A q * R ^ (E.card : ℝ) * t ^ (ctx.B_out - (m : ℝ) - ctx.θ) *
        ((t / R) ^ (m * k) * t ^ m) :=
      moment_box_algebra ht hR hE (A q) ctx.B_out ctx.θ

private def momentLocalization {m k : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (h : ℕ) (r : ℕ → ℕ)
    (S : ℕ → Set (Mat k m × E m)) (lb : ℕ → ℝ) : Prop :=
  ∃ (T : ℕ → Set (Mat k m × E m)) (n : ℕ)
    (wt : ℕ → Fin n → (Fin k → ℤ) → E k → ℝ) (C : ℕ → ℝ),
    (∀ q, MeasurableSet (T q)) ∧
    (∀ q, T q ⊆ S q) ∧
    (∀ q, T q ⊆ matBox k m ctx.B_chart ×ˢ Metric.closedBall 0 ctx.R_o) ∧
    IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (T q)).toReal) ∧
    IsSubpower ctx.ℓ C ∧ (∀ q, 0 ≤ C q) ∧
    (∀ q ω, ∀ Q ∈ momentCubes ctx (r q),
      Measurable (wt q ω Q) ∧ ∀ y, |wt q ω Q y| ≤ 1) ∧
    ∀ᶠ q in atTop, ∀ p ∈ T q, ∃ w : (Fin k → ℤ) → ℝ,
      (∀ Q ∈ momentCubes ctx (r q), 0 ≤ w Q) ∧
      (∑ Q ∈ momentCubes ctx (r q), w Q) * momentSide (r q) ^ (h : ℝ) ≤ C q ∧
      (∑ Q ∈ momentCubes ctx (r q), (w Q) ^ 2) *
        momentSide (r q) ^ (h : ℝ) ≤ (C q) ^ 2 ∧
      lb q ≤ ∑ ω : Fin n, ∑ Q ∈ momentCubes ctx (r q),
        w Q * |ctx.bandJ q b (Set.indicator (horizCube (r q) Q) (wt q ω Q)) p|

private theorem moment_chart_null {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    ctx.Λ q (matBox k m ctx.B_chart ×ˢ
      Metric.closedBall (0 : E m) ctx.R_o)ᶜ = 0 := by
  have hmat : MeasurableSet (matBox k m ctx.B_chart) := by
    change MeasurableSet {A : Fin m → Fin k → ℝ |
      ∀ i j, |A i j| ≤ ctx.B_chart}
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact measurableSet_le
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const
  have hball : MeasurableSet (Metric.closedBall (0 : E m) ctx.R_o) :=
    Metric.isClosed_closedBall.measurableSet
  have hA : ∀ᵐ A ∂(ctx.ξ q), A ∈ matBox k m ctx.B_chart :=
    ae_iff.mpr (ctx.h_supp q).2.2.1
  apply le_antisymm _ bot_le
  have hz := moment_joint_meas_le ctx q
    (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ
    (hmat.prod hball).compl (fun _ ↦ 0) (by
      filter_upwards [hA, (ctx.h_supp q).2.2.2.2.2] with A ha hu
      rw [Measure.map_apply measurable_prodMk_left (hmat.prod hball).compl]
      have he : Prod.mk A ⁻¹'
          (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ =
          (Metric.closedBall (0 : E m) ctx.R_o)ᶜ := by
        ext u
        simp [ha]
      rw [he, hu.1])
  simpa using hz

private theorem moment_exception_size {m k : ℕ} (ctx : Sec2Data m k)
    {κ ρ : ℝ} (hρκ : ((k : ℝ) + 1) * ρ < κ / 2)
    (r : ℕ → ℕ) (hlo : ∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q))
    {F : ℝ} (hF : 0 ≤ F) :
    ∀ᶠ q in atTop, F * ((momentCubes ctx (r q)).card : ℝ) * (ctx.ℓ q) ^ κ ≤
      (ctx.ℓ q) ^ (κ / 2) * momentSide (r q) := by
  obtain ⟨D, hD, hcard⟩ := momentCubes_card ctx
  have hδ : 0 < κ / 2 - ((k : ℝ) + 1) * ρ := sub_pos.mpr hρκ
  have hsmall := moment_subpower_absorb ctx
    (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero (F * D)) hδ
  filter_upwards [hsmall] with q hq
  let x := ctx.ℓ q
  let R := momentSide (r q)
  have hx : 0 < x := (ctx.hℓ_pos q).1
  have hR : 0 < R := momentSide_pos _
  have hneg : R ^ (-(k : ℝ)) ≤ (x ^ ρ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hR.le, Real.rpow_neg (Real.rpow_nonneg hx.le _)]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx _) _)
      (Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) (hlo q) (Nat.cast_nonneg _))
  calc
    F * ((momentCubes ctx (r q)).card : ℝ) * x ^ κ
        ≤ F * (D * (x ^ ρ) ^ (-(k : ℝ))) * x ^ κ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((hcard (r q)).trans (mul_le_mul_of_nonneg_left hneg hD.le)) hF)
        (Real.rpow_nonneg hx.le _)
    _ = F * D * x ^ (κ / 2 - ((k : ℝ) + 1) * ρ) *
        (x ^ (κ / 2) * x ^ ρ) := by
      rw [← Real.rpow_mul hx.le]
      have he : x ^ (ρ * -(k : ℝ)) * x ^ κ =
          x ^ (κ / 2 - ((k : ℝ) + 1) * ρ) * (x ^ (κ / 2) * x ^ ρ) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 1
        ring
      calc
        _ = F * D * (x ^ (ρ * -(k : ℝ)) * x ^ κ) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ 1 * (x ^ (κ / 2) * x ^ ρ) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ x ^ (κ / 2) * R := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (hlo q) (Real.rpow_nonneg hx.le _)

private theorem moment_remove_small {m k : ℕ} (ctx : Sec2Data m k)
    (S U : ℕ → Set (Mat k m × E m))
    (hmass : IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (S q)).toReal))
    {δ : ℝ} (hδ : 0 < δ)
    (hU : ∀ᶠ q in atTop, ctx.Λ q (U q) ≤ ENNReal.ofReal ((ctx.ℓ q) ^ δ)) :
    IsInvSubpower ctx.ℓ
      (fun q ↦ (ctx.Λ q (S q \ toMeasurable (ctx.Λ q) (U q))).toReal) := by
  have hhalf := IsInvSubpower.const_mul ctx.hℓ_pos ctx.hℓ_zero
    (by norm_num : (0 : ℝ) < 1 / 2) hmass
  have hsmall := moment_subpower_lt ctx
    (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero 1) hhalf hδ
  apply hhalf.of_le
  filter_upwards [hsmall, hU] with q hq hu
  let μ := ctx.Λ q
  let V := toMeasurable μ (U q)
  let T := S q \ V
  have hx := (ctx.hℓ_pos q).1
  have hp : 0 < (ctx.ℓ q) ^ δ := Real.rpow_pos_of_pos hx _
  have hs : μ (S q) ≠ ⊤ := by
    intro hs'
    change 1 * (ctx.ℓ q) ^ δ < 1 / 2 * (μ (S q)).toReal at hq
    rw [hs', ENNReal.toReal_top, mul_zero, one_mul] at hq
    exact hp.not_gt hq
  have hv : μ V ≤ ENNReal.ofReal ((ctx.ℓ q) ^ δ) := by
    unfold V
    rw [measure_toMeasurable]
    exact hu
  have hv' : μ V ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hv ENNReal.ofReal_lt_top)
  have ht : μ T ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt (measure_mono (show T ⊆ S q from diff_subset)) (lt_top_iff_ne_top.mpr hs))
  have hcov : S q ⊆ T ∪ V := by
    intro p hp'
    by_cases h : p ∈ V
    · exact Or.inr h
    · exact Or.inl ⟨hp', h⟩
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht, hv'⟩)
    ((measure_mono hcov).trans (measure_union_le T V))
  rw [ENNReal.toReal_add ht hv'] at hle
  have hvr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hp.le] at hvr
  change 1 * (ctx.ℓ q) ^ δ < 1 / 2 * (μ (S q)).toReal at hq
  change 1 / 2 * (μ (S q)).toReal ≤ (μ T).toReal
  linarith

private theorem moment_cube_radius {k : ℕ} (r : ℕ) (Q : Fin k → ℤ)
    {y : E k} (hy : y ∈ horizCube r Q) (i : Fin k) :
    |y i - horizCenter r Q i| ≤ momentSide r := by
  have hQ : Q i = ⌊(2 : ℝ) ^ r * y i⌋ :=
    congrFun (show horizCell r y = Q from hy).symm i
  have hR := momentSide_pos r
  have he : (2 : ℝ) ^ r * y i * momentSide r = y i := by
    simp only [momentSide, zpow_neg, zpow_natCast]
    field_simp
  have h1 := mul_le_mul_of_nonneg_right
    (Int.floor_le ((2 : ℝ) ^ r * y i)) hR.le
  have h2 := mul_le_mul_of_nonneg_right
    (Int.lt_floor_add_one ((2 : ℝ) ^ r * y i)).le hR.le
  rw [he] at h1 h2
  change |y i - ((Q i : ℝ) + 1 / 2) * momentSide r| ≤ momentSide r
  rw [hQ]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem moment_kernel_differentiation {m k : ℕ}
    (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (φ : E k → ℝ) (hφ : Measurable φ)
    (hφb : ∃ M : ℝ, ∀ᵐ x ∂μ, |φ x.1| ≤ M)
    (g : E m → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {B₀ B₁ : ℝ} (h₀ : ∀ v, ‖g v‖ ≤ B₀)
    (h₁ : ∀ v, ‖fderiv ℝ g v‖ ≤ B₁)
    (A : Mat k m) (u e : E m) :
    fderiv ℝ (fun v : E m ↦ ∫ x, φ x.1 * g (v - PA A x) ∂μ) u e =
      ∫ x, φ x.1 * fderiv ℝ g (u - PA A x) e ∂μ := by
  obtain ⟨M, hM⟩ := hφb
  let F : E m → Z k m → ℝ := fun v x ↦ φ x.1 * g (v - PA A x)
  let F' : E m → Z k m → E m →L[ℝ] ℝ :=
    fun v x ↦ φ x.1 • fderiv ℝ g (v - PA A x)
  have hpa : Continuous (PA A) :=
    continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hFm : ∀ v, AEStronglyMeasurable (F v) μ := by
    intro v
    exact ((hφ.comp measurable_fst).mul
      (hg.continuous.comp (continuous_const.sub hpa)).measurable).aestronglyMeasurable
  have hFi : Integrable (F u) μ := by
    refine (integrable_const (μ := μ) (M * B₀)).mono' (hFm u) ?_
    filter_upwards [hM] with x hx
    unfold F
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hx (h₀ _) (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hF'm : AEStronglyMeasurable (F' u) μ := by
    have hfg : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
      hg.fderiv_right (by simp)
    have hcont : Continuous (fderiv ℝ g) := hfg.continuous
    exact ((hφ.comp measurable_fst).smul
      (hcont.comp (continuous_const.sub hpa)).measurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ v ∈ (univ : Set (E m)), ‖F' v x‖ ≤ M * B₁ := by
    filter_upwards [hM] with x hx
    intro v _
    unfold F'
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hx (h₁ _) (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hdiff : ∀ᵐ x ∂μ, ∀ v ∈ (univ : Set (E m)),
      HasFDerivAt (fun w ↦ F w x) (F' v x) v := by
    refine Eventually.of_forall fun x v _ ↦ ?_
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) v).sub_const (PA A x)
    have hgd : HasFDerivAt (fun w ↦ g (w - PA A x))
        (fderiv ℝ g (v - PA A x)) v := by
      simpa [Function.comp_def] using
        ((hg.differentiable (by simp) (v - PA A x)).hasFDerivAt.comp v hsub)
    exact hgd.const_smul (φ x.1)
  have hint : Integrable (F' u) μ := by
    refine (integrable_const (μ := μ) (M * B₁)).mono' hF'm ?_
    filter_upwards [hbound] with x hx
    exact hx u (mem_univ _)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ ↦ M * B₁)
    (s := univ) (x₀ := u) univ_mem (Eventually.of_forall hFm) hFi
    hF'm hbound (integrable_const _) hdiff
  change fderiv ℝ (fun v ↦ ∫ x, F v x ∂μ) u e = _
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hint]
  rfl

private theorem moment_kernel_repr {m k : ℕ} (part : RadialDyadicPartition m)
    (j : ℕ) (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (b : OutputMultiIndex m) :
    ∃ g : E m → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ (d : ℕ) (v : E m), ‖iteratedFDeriv ℝ d g v‖ ≤
        ‖iteratedFDeriv ℝ (d + b.length) (part.kernel j) v‖) ∧
      ∀ φ : E k → ℝ, Measurable φ →
        (∃ M : ℝ, ∀ᵐ x ∂μ, |φ x.1| ≤ M) →
        ∀ p : Mat k m × E m,
          iterPartialU b (dyadicBand part j μ φ) p =
            ∫ x, φ x.1 * g (p.2 - PA p.1 x) ∂μ := by
  induction b with
  | nil =>
    exact ⟨part.kernel j, part.smooth j, fun _ _ ↦ le_rfl,
      fun _ _ _ _ ↦ rfl⟩
  | cons i b ih =>
    obtain ⟨g, hg, hnorm, hrepr⟩ := ih
    let e : E m := EuclideanSpace.single i (1 : ℝ)
    let ev : (E m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hev : ‖ev‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      calc
        ‖ev f‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
        _ = 1 * ‖f‖ := by simp [e]
    have hfg : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
      hg.fderiv_right (by simp)
    refine ⟨ev ∘ fderiv ℝ g, ev.contDiff.comp hfg, ?_, ?_⟩
    · intro d v
      calc
        ‖iteratedFDeriv ℝ d (ev ∘ fderiv ℝ g) v‖ ≤
            ‖ev‖ * ‖iteratedFDeriv ℝ d (fderiv ℝ g) v‖ := by
              exact ev.norm_iteratedFDeriv_comp_left hfg.contDiffAt (by simp)
        _ ≤ ‖iteratedFDeriv ℝ d (fderiv ℝ g) v‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hev
        _ = ‖iteratedFDeriv ℝ (d + 1) g v‖ := by
          rw [norm_iteratedFDeriv_fderiv]
        _ ≤ ‖iteratedFDeriv ℝ (d + (i :: b).length) (part.kernel j) v‖ := by
          rw [show d + (i :: b).length = d + 1 + b.length by
            simp only [List.length_cons]; omega]
          exact hnorm (d + 1) v
    · have hbd : ∀ d : ℕ, ∃ B : ℝ, ∀ v, ‖iteratedFDeriv ℝ d g v‖ ≤ B := by
        intro d
        obtain ⟨C, _, hC⟩ := part.decay (d + b.length) 0
        refine ⟨C * momentSide j ^ (-(m : ℝ) - ((d + b.length : ℕ) : ℝ)),
          fun v ↦ (hnorm d v).trans ?_⟩
        simpa only [momentSide, Nat.cast_zero, neg_zero, Real.rpow_zero,
          mul_one] using hC j v
      obtain ⟨B₀, h₀⟩ := hbd 0
      obtain ⟨B₁, h₁⟩ := hbd 1
      have h₀' : ∀ v, ‖g v‖ ≤ B₀ := fun v ↦ by
        simpa using h₀ v
      have h₁' : ∀ v, ‖fderiv ℝ g v‖ ≤ B₁ := by
        intro v
        have h := h₁ v
        rw [← norm_iteratedFDeriv_fderiv (n := 0)] at h
        simpa using h
      intro φ hφ hφb p
      have heq : (fun u : E m ↦ iterPartialU b (dyadicBand part j μ φ) (p.1, u)) =
          fun u ↦ ∫ x, φ x.1 * g (u - PA p.1 x) ∂μ :=
        funext fun u ↦ hrepr φ hφ hφb (p.1, u)
      rw [iterPartialU, partialU, heq]
      exact moment_kernel_differentiation μ φ hφ hφb g hg h₀' h₁' p.1 p.2 e

private def momentWords (k : ℕ) : ℕ → Finset (List (Fin k))
  | 0 => {[]}
  | n + 1 => momentWords k n ∪
      Finset.univ.biUnion (fun i : Fin k ↦
        (momentWords k n).image (fun l ↦ i :: l))

private theorem momentWords_mono (k : ℕ) : Monotone (momentWords k) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [momentWords]
  exact Finset.subset_union_left

private theorem momentWords_nil (k n : ℕ) : [] ∈ momentWords k n :=
  momentWords_mono k (Nat.zero_le n) (by simp [momentWords])

private theorem momentWords_cons {k n : ℕ} {l : List (Fin k)}
    (hl : l ∈ momentWords k n) (i : Fin k) :
    i :: l ∈ momentWords k (n + 1) := by
  rw [momentWords]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩)

private def momentWord {k : ℕ} (r : ℕ) (Q : Fin k → ℤ)
    (φ : E k → ℝ) : List (Fin k) → E k → ℝ
  | [] => Set.indicator (horizCube r Q) φ
  | i :: l => fun y ↦
      ((y i - horizCenter r Q i) / momentSide r) * momentWord r Q φ l y

private theorem momentWord_spec {k : ℕ} (r : ℕ) (Q : Fin k → ℤ)
    (φ : E k → ℝ) (hφ : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1)
    (l : List (Fin k)) :
    Measurable (momentWord r Q φ l) ∧
    (∀ y, |momentWord r Q φ l y| ≤ 1) ∧
    (∀ y, y ∉ horizCube r Q → momentWord r Q φ l y = 0) := by
  induction l with
  | nil =>
    rw [momentWord]
    refine ⟨hφ.indicator (measurableSet_horizCube _ _), ?_, ?_⟩
    · intro y
      by_cases hy : y ∈ horizCube r Q
      · rw [Set.indicator_of_mem hy]
        exact hφb y
      · rw [Set.indicator_of_notMem hy, abs_zero]
        exact zero_le_one
    · exact fun y hy ↦ Set.indicator_of_notMem hy _
  | cons i l ih =>
    rw [momentWord]
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable (fun y : E k ↦ y i) := by fun_prop
      exact ((hm.sub measurable_const).div_const _).mul ih.1
    · intro y
      by_cases hy : y ∈ horizCube r Q
      · have hR := momentSide_pos r
        have hcoord : |(y i - horizCenter r Q i) / momentSide r| ≤ 1 := by
          rw [abs_div, abs_of_pos hR]
          exact (div_le_one hR).mpr (moment_cube_radius r Q hy i)
        rw [abs_mul]
        exact (mul_le_mul hcoord (ih.2.1 y) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      · simp [ih.2.2 y hy]
    · intro y hy
      simp [ih.2.2 y hy]

private theorem momentWord_indicator {k : ℕ} (r : ℕ) (Q : Fin k → ℤ)
    (φ : E k → ℝ) (hφ : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1)
    (l : List (Fin k)) :
    Set.indicator (horizCube r Q) (momentWord r Q φ l) =
      momentWord r Q φ l := by
  funext y
  by_cases hy : y ∈ horizCube r Q
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy, (momentWord_spec r Q φ hφ hφb l).2.2 y hy]

private theorem moment_functional {m k : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (p : Mat k m × E m) :
    ∃ F : Z k m → ℝ, Integrable F (ctx.μ q) ∧
      ∀ ψ : E k → ℝ, Measurable ψ →
        (∃ M : ℝ, ∀ᵐ x ∂(ctx.μ q), |ψ x.1| ≤ M) →
        Integrable (fun x ↦ ψ x.1 * F x) (ctx.μ q) ∧
        ctx.bandJ q b ψ p = ∫ x, ψ x.1 * F x ∂(ctx.μ q) := by
  classical
  haveI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  choose g hg hnorm hrepr using fun j ↦
    moment_kernel_repr ctx.part j (ctx.μ q) b
  let J := Finset.range (ctx.jMax q + 1)
  let f : ℕ → Z k m → ℝ := fun j x ↦ g j (p.2 - PA p.1 x)
  have hf : ∀ j, Integrable (f j) (ctx.μ q) := by
    intro j
    obtain ⟨C, hC, hdec⟩ := ctx.part.decay b.length 0
    have hpa : Continuous (PA p.1) :=
      continuous_PA.comp (continuous_const.prodMk continuous_id)
    have hm : Continuous (f j) :=
      (hg j).continuous.comp (continuous_const.sub hpa)
    refine (integrable_const (μ := ctx.μ q)
      (C * momentSide j ^ (-(m : ℝ) - (b.length : ℝ)))).mono'
      hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    have hn := hnorm j 0 (p.2 - PA p.1 x)
    rw [norm_iteratedFDeriv_zero, Nat.zero_add] at hn
    refine hn.trans ?_
    simpa only [momentSide, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      using hdec j (p.2 - PA p.1 x)
  let F : Z k m → ℝ := fun x ↦ ∑ j ∈ J, f j x
  have hF : Integrable F (ctx.μ q) :=
    integrable_finsetSum _ fun j _ ↦ hf j
  refine ⟨F, hF, ?_⟩
  intro ψ hψ hψb
  obtain ⟨M, hM⟩ := hψb
  have hi : ∀ j, Integrable (fun x ↦ ψ x.1 * f j x) (ctx.μ q) := by
    intro j
    refine ((hf j).norm.const_mul M).mono'
      ((hψ.comp measurable_fst).aestronglyMeasurable.mul
        (hf j).aestronglyMeasurable) ?_
    filter_upwards [hM] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have heq : (fun x ↦ ψ x.1 * F x) =
      fun x ↦ ∑ j ∈ J, ψ x.1 * f j x := by
    funext x
    exact Finset.mul_sum _ _ _
  constructor
  · rw [heq]
    exact integrable_finsetSum _ fun j _ ↦ hi j
  · change ctx.bandJ q b ψ p = ∫ x, (fun x ↦ ψ x.1 * F x) x ∂(ctx.μ q)
    rw [heq, integral_finsetSum _ (fun j _ ↦ hi j)]
    unfold Sec2Data.bandJ truncSum
    exact Finset.sum_congr rfl fun j _ ↦ hrepr j ψ hψ ⟨M, hM⟩ p

private theorem moment_word_identities {m k : ℕ} (ctx : Sec2Data m k)
    (q r : ℕ) (b : OutputMultiIndex m) (p : Mat k m × E m)
    (φ : E k → ℝ) (hφ : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1) :
    ctx.bandJ q b φ p =
      ∑ Q ∈ momentCubes ctx r, ctx.bandJ q b (momentWord r Q φ []) p ∧
    ∀ (Q : Fin k → ℤ) (l : List (Fin k)) (i : Fin k),
      ctx.bandJ q b (fun y ↦ y i * momentWord r Q φ l y) p =
        horizCenter r Q i * ctx.bandJ q b (momentWord r Q φ l) p +
        momentSide r * ctx.bandJ q b (momentWord r Q φ (i :: l)) p := by
  classical
  obtain ⟨F, hF, hrep⟩ := moment_functional ctx q b p
  have hball : ∀ᵐ x ∂(ctx.μ q), x ∈ Metric.closedBall (0 : Z k m) ctx.R_s :=
    ae_iff.mpr (ctx.h_supp q).1
  have hfst : ∀ᵐ x ∂(ctx.μ q), x.1 ∈ Metric.closedBall (0 : E k) ctx.R_s := by
    filter_upwards [hball] with x hx
    exact (le_max_left _ _).trans
      (show max (dist x.1 0) (dist x.2 0) ≤ ctx.R_s from hx)
  have hw := fun Q l ↦ momentWord_spec r Q φ hφ hφb l
  have hr := fun Q l ↦ hrep (momentWord r Q φ l) (hw Q l).1
    ⟨1, Eventually.of_forall fun x ↦ (hw Q l).2.1 x.1⟩
  constructor
  · rw [(hrep φ hφ ⟨1, Eventually.of_forall fun x ↦ hφb x.1⟩).2]
    calc
      (∫ x, φ x.1 * F x ∂(ctx.μ q)) =
          ∫ x, ∑ Q ∈ momentCubes ctx r, momentWord r Q φ [] x.1 * F x
            ∂(ctx.μ q) := by
        apply integral_congr_ae
        filter_upwards [hfst] with x hx
        have hmem : horizCell r x.1 ∈ momentCubes ctx r :=
          (mem_momentCubes ctx r _).mpr ⟨x.1, hx, rfl⟩
        rw [Finset.sum_eq_single_of_mem _ hmem]
        · rw [momentWord, Set.indicator_of_mem
            (show x.1 ∈ horizCube r (horizCell r x.1) from rfl)]
        · intro Q _ hQ
          have hn : x.1 ∉ horizCube r Q := fun h ↦ hQ (Eq.symm h)
          rw [momentWord, Set.indicator_of_notMem hn, zero_mul]
      _ = _ := by
        rw [integral_finsetSum _ (fun Q _ ↦ (hr Q []).1)]
        exact Finset.sum_congr rfl fun Q _ ↦ (hr Q []).2.symm
  · intro Q l i
    have hm : Measurable (fun y : E k ↦ y i) := by fun_prop
    have hb : ∃ M : ℝ, ∀ᵐ x ∂(ctx.μ q),
        |x.1 i * momentWord r Q φ l x.1| ≤ M := by
      refine ⟨ctx.R_s, ?_⟩
      filter_upwards [hfst] with x hx
      have hn : ‖x.1‖ ≤ ctx.R_s := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((hw Q l).2.1 _)).trans
        ((moment_coord_le _ _).trans hn)
    rw [(hrep (fun y ↦ y i * momentWord r Q φ l y)
        (hm.mul (hw Q l).1) hb).2,
      (hr Q l).2, (hr Q (i :: l)).2,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hr Q l).1.const_mul _) ((hr Q (i :: l)).1.const_mul _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    simp only [momentWord]
    have hR := momentSide_pos r
    field_simp
    <;> ring

private theorem moment_word_chain {k N : ℕ} (a : List (Fin k) → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (ha : 0 < |a []|)
    (hmax : ∀ l ∈ momentWords k N, |a l| < B ^ N * |a []|) :
    ∃ l ∈ momentWords k N, |a []| ≤ |a l| ∧
      ∀ i, |a (i :: l)| ≤ B * |a l| := by
  by_contra! hn
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have hstep : ∀ n : ℕ, n ≤ N →
      ∃ l ∈ momentWords k n, B ^ n * |a []| ≤ |a l| := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨[], momentWords_nil _ _, by simp⟩
    | succ n ih =>
      intro hnN
      obtain ⟨l, hl, hle⟩ := ih (by omega)
      have hlarge := (le_mul_of_one_le_left ha.le (one_le_pow₀ hB (n := n))).trans hle
      obtain ⟨i, hi⟩ := hn l (momentWords_mono k (by omega : n ≤ N) hl) hlarge
      refine ⟨i :: l, momentWords_cons hl i, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hle hpos.le).trans hi.le
  obtain ⟨l, hl, hle⟩ := hstep N le_rfl
  exact (hmax l hl).not_ge hle

private theorem moment_graph_coefficients {m k h : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (coord : Fin m)
    (cols : Fin h ↪ Fin k) (rows : Fin (h + 1) → E k → ℝ)
    (p : Mat k m × E m) {L : ℝ} (hL : 0 < L)
    (hdet : L ≤ |(minorMatrix ctx q b coord cols rows p).det|) :
    ∃ (a : E k) (G : (Fin h → ℝ) →ₗ[ℝ] E k),
      ∀ (ψ : E k → ℝ) (τ : ℝ), 0 < τ →
      (∀ e : Fin k, (∀ d, cols d ≠ e) →
        |(augMinorMatrix ctx q b coord cols rows ψ e p).det| < τ) →
      ∀ i : Fin k,
        |ctx.bandJ q (coord :: b) (fun y ↦ y i * ψ y) p -
          (a i * ctx.bandJ q (coord :: b) ψ p +
            G (fun d ↦ ctx.bandJ q (coord :: b)
              (fun y ↦ y (cols d) * ψ y) p) i)| ≤ τ / L := by
  classical
  let T := fun ψ : E k → ℝ ↦ ctx.bandJ q (coord :: b) ψ p
  let Y := fun (ψ : E k → ℝ) (i : Fin k) ↦ T (fun y ↦ y i * ψ y)
  let M := minorMatrix ctx q b coord cols rows p
  let j := Fin.last (h + 1)
  have hD : 0 < |M.det| := hL.trans_le hdet
  have hD0 : M.det ≠ 0 := abs_pos.mp hD
  have hcast (d : Fin (h + 1)) : j.succAbove d = d.castSucc := by
    have hd : d.castSucc < j := d.isLt
    simp [Fin.succAbove, hd]
  have hcoeff : ∀ i : Fin k, ∃ (a : ℝ) (g : Fin h → ℝ),
      ∀ (ψ : E k → ℝ) (τ : ℝ), 0 < τ →
      (∀ e : Fin k, (∀ d, cols d ≠ e) →
        |(augMinorMatrix ctx q b coord cols rows ψ e p).det| < τ) →
      |Y ψ i - (a * T ψ + ∑ d, g d * Y ψ (cols d))| ≤ τ / L := by
    intro i
    by_cases hi : ∃ d, cols d = i
    · obtain ⟨d, rfl⟩ := hi
      refine ⟨0, fun e ↦ if e = d then 1 else 0, ?_⟩
      intro ψ τ hτ _
      simpa [ite_mul] using (div_nonneg hτ.le hL.le)
    let A := fun ψ : E k → ℝ ↦
      augMinorMatrix ctx q b coord cols rows ψ i p
    have hdelete (ψ : E k → ℝ) (c : Fin (h + 2)) :
        (A ψ).submatrix j.succAbove c.succAbove =
          (A (fun _ ↦ 0)).submatrix j.succAbove c.succAbove := by
      ext d e
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hcast]
      simp [A, augMinorMatrix, d.isLt]
    have hminor (ψ : E k → ℝ) :
        (A ψ).submatrix j.succAbove j.succAbove = M := by
      ext d c
      rw [Matrix.submatrix_apply, hcast, hcast]
      refine Fin.cases ?_ (fun l ↦ ?_) c
      · simp [A, M, augMinorMatrix, minorMatrix, d.isLt]
      · simp [A, M, augMinorMatrix, minorMatrix, d.isLt, l.isLt]
    let co := fun c : Fin (h + 1) ↦
      (-1 : ℝ) ^ (j.val + c.val) *
        ((A (fun _ ↦ 0)).submatrix j.succAbove c.castSucc.succAbove).det
    have hexpand (ψ : E k → ℝ) :
        (A ψ).det =
          co 0 * T ψ + (∑ d : Fin h, co d.succ * Y ψ (cols d)) +
            M.det * Y ψ i := by
      have hzero : A ψ j (Fin.castSucc (0 : Fin (h + 1))) = T ψ := by
        simp [A, j, augMinorMatrix, T]
      have hsucc (d : Fin h) :
          A ψ j d.succ.castSucc = Y ψ (cols d) := by
        simp [A, j, augMinorMatrix, Y, T, d.isLt]
      have hlast : A ψ j j = Y ψ i := by
        simp [A, j, augMinorMatrix, Y, T]
      have hsign : (-1 : ℝ) ^ (j.val + j.val) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hterm (c : Fin (h + 1)) :
          (-1 : ℝ) ^ (j.val + c.castSucc.val) * A ψ j c.castSucc *
            ((A ψ).submatrix j.succAbove c.castSucc.succAbove).det =
          co c * A ψ j c.castSucc := by
        rw [hdelete ψ c.castSucc]
        exact mul_right_comm _ _ _
      rw [Matrix.det_succ_row _ j, Fin.sum_univ_castSucc]
      apply congrArg₂ (· + ·)
      · rw [Fin.sum_univ_succ, hterm, hzero]
        apply congrArg (co 0 * T ψ + ·)
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hterm, hsucc]
      · change (-1 : ℝ) ^ (j.val + j.val) * A ψ j j *
            ((A ψ).submatrix j.succAbove j.succAbove).det = _
        rw [hsign, one_mul, hminor, hlast, mul_comm]
    let z := -1 / M.det
    refine ⟨z * co 0, fun d ↦ z * co d.succ, ?_⟩
    intro ψ τ hτ haug
    have hau : |(A ψ).det| < τ :=
      haug i (fun d hd ↦ hi ⟨d, hd⟩)
    have hsum : (∑ d, z * co d.succ * Y ψ (cols d)) =
        z * ∑ d, co d.succ * Y ψ (cols d) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ mul_assoc _ _ _
    rw [hsum]
    have he :
        Y ψ i - (z * co 0 * T ψ +
          z * ∑ d, co d.succ * Y ψ (cols d)) = (A ψ).det / M.det := by
      rw [hexpand]
      unfold z
      field_simp
      <;> ring
    rw [he, abs_div]
    exact (div_le_div_of_nonneg_right hau.le hD.le).trans
      (div_le_div_of_nonneg_left hτ.le hL hdet)
  choose a g hag using hcoeff
  let G : (Fin h → ℝ) →ₗ[ℝ] E k :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ d, g i d * x d)
      map_add' := by
        intro x y
        ext i
        change (∑ d, g i d * (x d + y d)) =
          (∑ d, g i d * x d) + ∑ d, g i d * y d
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        change (∑ d, g i d * (c * x d)) = c * ∑ d, g i d * x d
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ mul_left_comm _ _ _ }
  exact ⟨WithLp.toLp 2 a, G, fun ψ τ hτ haug i ↦ hag i ψ τ hτ haug⟩

private theorem moment_center_separated {k : ℕ} (r : ℕ)
    {Q Q' : Fin k → ℤ}
    (h : ∀ i, |horizCenter r Q' i - horizCenter r Q i| ≤ momentSide r / 2) :
    Q' = Q := by
  funext i
  have hR := momentSide_pos r
  have hi := h i
  change |((Q' i : ℝ) + 1 / 2) * momentSide r -
    ((Q i : ℝ) + 1 / 2) * momentSide r| ≤ momentSide r / 2 at hi
  rw [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_pos hR] at hi
  have hhalf : |(Q' i : ℝ) - (Q i : ℝ)| ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ hR
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hhalf
  have h1 : Q' i < Q i + 1 := by
    exact_mod_cast (show (Q' i : ℝ) < (Q i : ℝ) + 1 by linarith)
  have h2 : Q i < Q' i + 1 := by
    exact_mod_cast (show (Q i : ℝ) < (Q' i : ℝ) + 1 by linarith)
  omega

private theorem moment_tube_count {m k h : ℕ} (ctx : Sec2Data m k) :
    ∃ C > 0, ∀ (r n : ℕ) (a : E k) (G : (Fin h → ℝ) →ₗ[ℝ] E k)
      (s : Finset (Fin k → ℤ)), s ⊆ momentCubes ctx r →
      (∀ Q ∈ s, ∃ z : Fin h → ℝ, ∀ i,
        |horizCenter r Q i - (a i + G z i)| ≤
          3 * (2 : ℝ) ^ n * momentSide r) →
      (s.card : ℝ) ≤ C * momentSide r ^ (-(h : ℝ)) * ((2 : ℝ) ^ n) ^ k := by
  classical
  let L := ctx.R_s + 1
  let A := ((k : ℝ) + 1) * (6 + 2 * L)
  let B := (h : ℝ) + 7
  have hRs := ctx.hR_s
  have hL : 0 < L := by unfold L; positivity
  have hA : 1 ≤ A := by
    unfold A
    exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨(3 * A) ^ h * (6 * B) ^ k, by positivity, ?_⟩
  intro r n a G s hs hwitness
  let R := momentSide r
  let b := (2 : ℝ) ^ n
  let W := b * R
  have hR : 0 < R := momentSide_pos r
  have hR1 : R ≤ 1 := momentSide_le_one r
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hb0 := zero_lt_one.trans_le hb
  have hW : 0 < W := mul_pos hb0 hR
  have hRW : R ≤ W := le_mul_of_one_le_left hR.le hb
  have hWb : W ≤ b := mul_le_of_le_one_right hb0.le hR1
  change (s.card : ℝ) ≤
    (3 * A) ^ h * (6 * B) ^ k * R ^ (-(h : ℝ)) * b ^ k
  rcases s.eq_empty_or_nonempty with hs0 | ⟨Q₀, hQ₀⟩
  · rw [hs0, Finset.card_empty, Nat.cast_zero]
    positivity
  let K := LinearMap.range G
  let d := Module.finrank ℝ K
  have hdim : d ≤ h := by
    simpa [d, K] using LinearMap.finrank_range_le G
  let e : K ≃ₗᵢ[ℝ] E d := (stdOrthonormalBasis ℝ K).repr
  have hw : ∀ Q : Fin k → ℤ, ∃ v : K, Q ∈ s → ∀ i,
      |horizCenter r Q i - (a i + (v : E k) i)| ≤ 3 * W := by
    intro Q
    by_cases hQ : Q ∈ s
    · obtain ⟨z, hz⟩ := hwitness Q hQ
      refine ⟨⟨G z, z, rfl⟩, fun _ i ↦ ?_⟩
      have hi := hz i
      change |horizCenter r Q i - (a i + G z i)| ≤ 3 * (b * R)
      rw [← mul_assoc]
      exact hi
    · exact ⟨0, fun h ↦ (hQ h).elim⟩
  choose w hw' using hw
  have hdiff : ∀ Q ∈ s, ∀ Q' ∈ s, ∀ i,
      |(horizCenter r Q' i - horizCenter r Q i) -
        ((w Q' : E k) i - (w Q : E k) i)| ≤ 6 * W := by
    intro Q hQ Q' hQ' i
    obtain ⟨h1, h2⟩ := abs_le.mp (hw' Q hQ i)
    obtain ⟨h3, h4⟩ := abs_le.mp (hw' Q' hQ' i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let f : (Fin k → ℤ) → Fin d → ℝ :=
    fun Q i ↦ e (w Q - w Q₀) i
  have hf : ∀ Q ∈ s, ∀ i, |f Q i| ≤ A * b := by
    intro Q hQ i
    refine (moment_coord_le (e (w Q - w Q₀)) i).trans ?_
    rw [e.norm_map]
    change ‖(w Q : E k) - (w Q₀ : E k)‖ ≤ A * b
    unfold A
    rw [mul_assoc]
    refine moment_norm_le _ (by positivity) ?_
    intro l
    change |(w Q : E k) l - (w Q₀ : E k) l| ≤ (6 + 2 * L) * b
    obtain ⟨h1, h2⟩ := abs_le.mp (hdiff Q₀ hQ₀ Q hQ l)
    have hc : |horizCenter r Q l| ≤ L :=
      moment_center_le ctx r Q (hs hQ) l
    have hc₀ : |horizCenter r Q₀ l| ≤ L :=
      moment_center_le ctx r Q₀ (hs hQ₀) l
    obtain ⟨h3, h4⟩ := abs_le.mp hc
    obtain ⟨h5, h6⟩ := abs_le.mp hc₀
    have hLb := le_mul_of_one_le_right hL.le hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let μ := (Measure.count : Measure (Fin k → ℤ))
  let Z := (6 * B * b) ^ k
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hcell : ∀ u : Set (Fin k → ℤ), u ⊆ (s : Set (Fin k → ℤ)) →
      (∀ Q ∈ u, ∀ Q' ∈ u, ∀ i, |f Q' i - f Q i| ≤ W) →
      μ u ≤ ENNReal.ofReal Z := by
    intro u hu hgrid
    rcases u.eq_empty_or_nonempty with hu0 | ⟨Q₁, hQ₁⟩
    · simp [hu0]
    let g : (Fin k → ℤ) → Fin k → ℝ :=
      fun Q i ↦ horizCenter r Q i - horizCenter r Q₁ i
    have hg : ∀ Q ∈ u, ∀ i, |g Q i| ≤ B * W := by
      intro Q hQ i
      have hvec : ‖e (w Q - w Q₀) - e (w Q₁ - w Q₀)‖ ≤
          ((d : ℝ) + 1) * W :=
        moment_norm_le _ hW.le (fun l ↦ hgrid Q₁ hQ₁ Q hQ l)
      rw [← map_sub, sub_sub_sub_cancel_right, e.norm_map] at hvec
      have hcoord : |(w Q : E k) i - (w Q₁ : E k) i| ≤
          ((d : ℝ) + 1) * W :=
        (moment_coord_le ((w Q : E k) - (w Q₁ : E k)) i).trans hvec
      have hd : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hdim
      have hdW := mul_le_mul_of_nonneg_right hd hW.le
      obtain ⟨h1, h2⟩ := abs_le.mp (hdiff Q₁ (hu hQ₁) Q (hu hQ) i)
      obtain ⟨h3, h4⟩ := abs_le.mp hcoord
      unfold g B
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsmall : ∀ v : Set (Fin k → ℤ), v ⊆ u →
        (∀ Q ∈ v, ∀ Q' ∈ v, ∀ i, |g Q' i - g Q i| ≤ R / 2) →
        μ v ≤ ENNReal.ofReal 1 := by
      intro v _ hv
      rcases v.eq_empty_or_nonempty with hv0 | ⟨Q₂, hQ₂⟩
      · simp [hv0]
      have hsub : v ⊆ {Q₂} := by
        intro Q hQ
        apply moment_center_separated r
        intro i
        have hi := hv Q₂ hQ₂ Q hQ i
        unfold g at hi
        rw [sub_sub_sub_cancel_right] at hi
        exact hi
      exact (measure_mono hsub).trans (by simp [μ])
    have ht : R / 2 ≤ B * W :=
      (half_le_self hR.le).trans
        (hRW.trans (le_mul_of_one_le_left hW.le hB))
    have hgrid' := moment_grid μ u g (half_pos hR) ht zero_le_one hg hsmall
    have he : 3 * (B * W / (R / 2)) = 6 * B * b := by
      unfold W
      field_simp
      <;> ring
    simpa only [Z, Fintype.card_fin, he, mul_one] using hgrid'
  have hWA : W ≤ A * b :=
    hWb.trans (le_mul_of_one_le_left hb0.le hA)
  have htotal := moment_grid μ (s : Set (Fin k → ℤ)) f hW hWA hZ hf hcell
  have he : A * b / W = A / R := by
    unfold W
    field_simp
  rw [Fintype.card_fin, he] at htotal
  have hAR : 1 ≤ 3 * (A / R) := by
    have h1 := (one_le_div hR).mpr (hR1.trans hA)
    linarith
  apply (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ (3 * A) ^ h * (6 * B) ^ k * R ^ (-(h : ℝ)) * b ^ k
      by positivity)).mp
  rw [ENNReal.ofReal_natCast, ← Measure.count_apply_finset s]
  refine htotal.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    (3 * (A / R)) ^ d * Z ≤ (3 * (A / R)) ^ h * Z :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hAR hdim) hZ
    _ = (3 * A) ^ h * (6 * B) ^ k * R ^ (-(h : ℝ)) * b ^ k := by
      unfold Z
      rw [Real.rpow_neg hR.le, Real.rpow_natCast,
        ← mul_div_assoc, div_pow, mul_pow (6 * B) b]
      ring

private theorem moment_shell_sum {k : ℕ} (s : Finset (Fin k → ℤ))
    (level : (Fin k → ℤ) → ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hcount : ∀ n : ℕ,
      ((s.filter (fun Q ↦ level Q = n)).card : ℝ) ≤ D * ((2 : ℝ) ^ n) ^ k) :
    (∑ Q ∈ s, (((2 : ℝ) ^ level Q) ^ (k + 1))⁻¹) ≤ 2 * D := by
  classical
  let J := s.image level
  let v := fun n : ℕ ↦ (((2 : ℝ) ^ n) ^ (k + 1))⁻¹
  have hsum : (∑ Q ∈ s, v (level Q)) =
      ∑ n ∈ J, ((s.filter (fun Q ↦ level Q = n)).card : ℝ) * v n := by
    calc
      (∑ Q ∈ s, v (level Q)) =
          ∑ Q ∈ s, ∑ n ∈ J, if level Q = n then v n else 0 := by
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        have hm : level Q ∈ J := Finset.mem_image_of_mem _ hQ
        simp [hm]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ n ∈ J,
      ((s.filter (fun Q ↦ level Q = n)).card : ℝ) * v n ≤
        D * (1 / 2 : ℝ) ^ n := by
    intro n _
    calc
      _ ≤ D * ((2 : ℝ) ^ n) ^ k * v n :=
        mul_le_mul_of_nonneg_right (hcount n) (by unfold v; positivity)
      _ = D * (1 / 2 : ℝ) ^ n := by
        unfold v
        rw [pow_succ ((2 : ℝ) ^ n) k, div_pow, one_pow]
        field_simp
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hgeo : (∑ n ∈ J, (1 / 2 : ℝ) ^ n) ≤ 2 := by
    have hle := (summable_geometric_of_lt_one h0 h1).sum_le_tsum J
      (fun n _ ↦ pow_nonneg h0 n)
    rw [tsum_geometric_of_lt_one h0 h1] at hle
    norm_num at hle
    exact hle
  change (∑ Q ∈ s, v (level Q)) ≤ _
  rw [hsum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hgeo hD

private theorem moment_word_witness {k h : ℕ} (r : ℕ) (Q : Fin k → ℤ)
    (a : E k) (G : (Fin h → ℝ) →ₗ[ℝ] E k)
    (f : List (Fin k) → ℝ) (z : List (Fin k) → Fin h → ℝ)
    {ε A : ℝ} (hε : 0 < ε) (hA : ∀ l ∈ momentWords k (k + 1), |f l| ≤ A)
    (hlarge : ε < |f []|)
    (herr : ∀ l ∈ momentWords k (k + 1), ∀ i : Fin k,
      |horizCenter r Q i * f l + momentSide r * f (i :: l) -
        (a i * f l + G (z l) i)| ≤ ε * momentSide r) :
    ∃ n : ℕ, |f []| ≤ (((2 : ℝ) ^ n) ^ (k + 1))⁻¹ * A ∧
      ∃ v : Fin h → ℝ, ∀ i,
        |horizCenter r Q i - (a i + G v i)| ≤
          3 * (2 : ℝ) ^ n * momentSide r := by
  have hf := hε.trans hlarge
  have hratio : 1 ≤ A / |f []| :=
    (one_le_div hf).mpr (hA [] (momentWords_nil _ _))
  have hbase : (1 : ℝ) < 2 ^ (k + 1) :=
    one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio hbase
  have heq : ∀ j : ℕ, ((2 : ℝ) ^ (k + 1)) ^ j = ((2 : ℝ) ^ j) ^ (k + 1) := by
    intro j
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [heq] at hn hn'
  have hweight : |f []| ≤ (((2 : ℝ) ^ n) ^ (k + 1))⁻¹ * A := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hf).mp hn
  have hmax : ∀ l ∈ momentWords k (k + 1),
      |f l| < ((2 : ℝ) ^ (n + 1)) ^ (k + 1) * |f []| :=
    fun l hl ↦ (hA l hl).trans_lt ((div_lt_iff₀ hf).mp hn')
  obtain ⟨l, hl, hfl, hnext⟩ :=
    moment_word_chain f (one_le_pow₀ (by norm_num)) hf hmax
  have hfl0 := hf.trans_le hfl
  have hne : f l ≠ 0 := abs_pos.mp hfl0
  have hR := momentSide_pos r
  have hn1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨n, hweight, (f l)⁻¹ • z l, fun i ↦ ?_⟩
  have hi := herr l hl i
  have he : (horizCenter r Q i -
      (a i + G ((f l)⁻¹ • z l) i)) * f l =
      (horizCenter r Q i * f l + momentSide r * f (i :: l) -
        (a i * f l + G (z l) i)) - momentSide r * f (i :: l) := by
    rw [map_smul]
    change (horizCenter r Q i - (a i + (f l)⁻¹ * G (z l) i)) * f l = _
    field_simp
    <;> ring
  apply le_of_mul_le_mul_right _ hfl0
  rw [← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hR]
  have hfirst : ε * momentSide r ≤
      (2 : ℝ) ^ n * |f l| * momentSide r :=
    mul_le_mul_of_nonneg_right
      ((hlarge.le.trans hfl).trans (le_mul_of_one_le_left hfl0.le hn1)) hR.le
  have hsecond := mul_le_mul_of_nonneg_left (hnext i) hR.le
  rw [pow_succ] at hsecond
  linarith

private theorem moment_pointwise_family {m k h : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (coord : Fin m)
    (φ : ℕ → E k → ℝ) (hφ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
    (hh : h ≤ k) (cols : Fin h ↪ Fin k)
    (rows : ℕ → Fin (h + 1) → E k → ℝ)
    (hrows : ∀ q d, Measurable (rows q d) ∧ ∀ y, |rows q d y| ≤ 1) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ q r : ℕ,
      ∃ wt : Fin n → (Fin k → ℤ) → E k → ℝ,
        (∀ ω, ∀ Q ∈ momentCubes ctx r,
          Measurable (wt ω Q) ∧ ∀ y, |wt ω Q y| ≤ 1) ∧
        ∀ (p : Mat k m × E m) (L τ : ℝ), 0 < L → 0 < τ →
          L ≤ |ctx.bandJ q (coord :: b) (φ q) p| →
          L ≤ |(minorMatrix ctx q b coord cols (rows q) p).det| →
          C * ((momentCubes ctx r).card : ℝ) * τ ≤ L ^ 2 * momentSide r →
          (h < k → ∀ ω, ∀ Q ∈ momentCubes ctx r, ∀ e : Fin k,
            (∀ d, cols d ≠ e) →
            |(augMinorMatrix ctx q b coord cols (rows q)
              (Set.indicator (horizCube r Q) (wt ω Q)) e p).det| < τ) →
          ∃ w : (Fin k → ℤ) → ℝ,
            (∀ Q ∈ momentCubes ctx r, 0 ≤ w Q) ∧
            (∑ Q ∈ momentCubes ctx r, w Q) * momentSide r ^ (h : ℝ) ≤ C ∧
            (∑ Q ∈ momentCubes ctx r, (w Q) ^ 2) *
              momentSide r ^ (h : ℝ) ≤ C ^ 2 ∧
            L ≤ ∑ ω : Fin n, ∑ Q ∈ momentCubes ctx r,
              w Q * |ctx.bandJ q (coord :: b)
                (Set.indicator (horizCube r Q) (wt ω Q)) p| := by
  classical
  let W := momentWords k (k + 1)
  let n := Fintype.card ↥W
  let e : Fin n ≃ ↥W := (Fintype.equivFin ↥W).symm
  obtain ⟨D, hD, hcount⟩ := moment_tube_count (h := h) ctx
  let C := 4 * D + 2
  have hC : 0 < C := by unfold C; positivity
  have hC2 : 2 ≤ C := by unfold C; linarith
  refine ⟨n, C, hC, fun q r ↦ ?_⟩
  let wt := fun ω : Fin n ↦ fun Q : Fin k → ℤ ↦
    momentWord r Q (φ q) (e ω).val
  have hwt : ∀ ω, ∀ Q ∈ momentCubes ctx r,
      Measurable (wt ω Q) ∧ ∀ y, |wt ω Q y| ≤ 1 := by
    intro ω Q _
    have hw := momentWord_spec r Q (φ q) (hφ q).1 (hφ q).2 (e ω).val
    exact ⟨hw.1, hw.2.1⟩
  refine ⟨wt, hwt, ?_⟩
  intro p L τ hL hτ hmain hdet hsmall haug
  let T := fun ψ : E k → ℝ ↦ ctx.bandJ q (coord :: b) ψ p
  let Qs := momentCubes ctx r
  let R := momentSide r
  let ε := τ / L / R
  let f := fun Q l ↦ T (momentWord r Q (φ q) l)
  let A := fun Q ↦ ∑ ω : Fin n, |f Q (e ω).val|
  have hR : 0 < R := momentSide_pos r
  have hε : 0 < ε := by unfold ε; positivity
  have hA : ∀ Q, 0 ≤ A Q :=
    fun Q ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hmax : ∀ Q, ∀ l ∈ W, |f Q l| ≤ A Q := by
    intro Q l hl
    let x : ↥W := ⟨l, hl⟩
    have hle := Finset.single_le_sum
      (f := fun ω : Fin n ↦ |f Q (e ω).val|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (e.symm x))
    rw [e.apply_symm_apply] at hle
    exact hle
  have hind : ∀ ω : Fin n, ∀ Q,
      Set.indicator (horizCube r Q) (wt ω Q) = momentWord r Q (φ q) (e ω).val :=
    fun ω Q ↦ momentWord_indicator r Q (φ q) (hφ q).1 (hφ q).2 (e ω).val
  obtain ⟨hsum, hstep⟩ :=
    moment_word_identities ctx q r (coord :: b) p (φ q) (hφ q).1 (hφ q).2
  obtain ⟨a, G, hgraph⟩ :=
    moment_graph_coefficients ctx q b coord cols (rows q) p hL hdet
  have hminor : ∀ Q ∈ Qs, ∀ l ∈ W, ∀ i : Fin k, (∀ d, cols d ≠ i) →
      |(augMinorMatrix ctx q b coord cols (rows q)
        (momentWord r Q (φ q) l) i p).det| < τ := by
    intro Q hQ l hl i hi
    have hlt : h < k := by
      by_contra hn
      have heq : h = k := by omega
      have hsurj : Function.Surjective cols :=
        (Fintype.bijective_iff_injective_and_card cols).mpr
          ⟨cols.injective, by simp [heq]⟩ |>.2
      obtain ⟨d, hd⟩ := hsurj i
      exact hi d hd
    let x : ↥W := ⟨l, hl⟩
    have ha := haug hlt (e.symm x) Q hQ i hi
    rw [hind, e.apply_symm_apply] at ha
    exact ha
  let z := fun Q l (d : Fin h) ↦
    T (fun y ↦ y (cols d) * momentWord r Q (φ q) l y)
  have herr : ∀ Q ∈ Qs, ∀ l ∈ W, ∀ i : Fin k,
      |horizCenter r Q i * f Q l + R * f Q (i :: l) -
        (a i * f Q l + G (z Q l) i)| ≤ ε * R := by
    intro Q hQ l hl i
    have hi := hgraph (momentWord r Q (φ q) l) τ hτ (hminor Q hQ l hl) i
    rw [hstep Q l i] at hi
    have he : ε * R = τ / L := div_mul_cancel₀ _ hR.ne'
    rw [he]
    exact hi
  let s := Qs.filter fun Q ↦ ε < |f Q []|
  have hwitness : ∀ Q : Fin k → ℤ, ∃ j : ℕ, Q ∈ s →
      |f Q []| ≤ (((2 : ℝ) ^ j) ^ (k + 1))⁻¹ * A Q ∧
      ∃ v : Fin h → ℝ, ∀ i,
        |horizCenter r Q i - (a i + G v i)| ≤ 3 * (2 : ℝ) ^ j * R := by
    intro Q
    by_cases hQ : Q ∈ s
    · obtain ⟨hQ', hlarge⟩ := Finset.mem_filter.mp hQ
      obtain ⟨j, hj⟩ := moment_word_witness r Q a G (f Q) (z Q)
        hε (hmax Q) hlarge (herr Q hQ')
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨0, fun h ↦ (hQ h).elim⟩
  choose level hlevel using hwitness
  let v := fun Q ↦ if Q ∈ s then (((2 : ℝ) ^ level Q) ^ (k + 1))⁻¹ else 0
  let w := fun Q ↦ 2 * v Q
  have hv : ∀ Q, 0 ≤ v Q := by
    intro Q
    unfold v
    split <;> positivity
  have hv1 : ∀ Q, v Q ≤ 1 := by
    intro Q
    unfold v
    split
    · rw [← one_div]
      exact (div_le_one (by positivity)).mpr
        (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    · exact zero_le_one
  have hcard : ∀ j : ℕ,
      ((s.filter (fun Q ↦ level Q = j)).card : ℝ) ≤
        D * R ^ (-(h : ℝ)) * ((2 : ℝ) ^ j) ^ k := by
    intro j
    apply hcount r j a G
    · intro Q hQ
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    · intro Q hQ
      obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hQ
      have ht := (hlevel Q hs).2
      rw [hj] at ht
      exact ht
  have hsumv : (∑ Q ∈ Qs, v Q) ≤ 2 * (D * R ^ (-(h : ℝ))) := by
    have hs := moment_shell_sum s level
      (show 0 ≤ D * R ^ (-(h : ℝ)) by positivity) hcard
    have he : Qs.filter (fun Q ↦ Q ∈ s) = s := by
      ext Q
      exact Finset.mem_filter.trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    unfold v
    rw [← Finset.sum_filter, he]
    exact hs
  have hP : 0 < R ^ (h : ℝ) := Real.rpow_pos_of_pos hR _
  have hsumw : (∑ Q ∈ Qs, w Q) * R ^ (h : ℝ) ≤ C := by
    unfold w
    rw [← Finset.mul_sum]
    calc
      _ ≤ 2 * (2 * (D * R ^ (-(h : ℝ)))) * R ^ (h : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsumv (by norm_num)) hP.le
      _ = 4 * D := by
        rw [Real.rpow_neg hR.le]
        field_simp
        <;> ring
      _ ≤ C := by unfold C; linarith
  have hsumw2 : (∑ Q ∈ Qs, w Q ^ 2) * R ^ (h : ℝ) ≤ C ^ 2 := by
    have hle : (∑ Q ∈ Qs, w Q ^ 2) ≤ 2 * ∑ Q ∈ Qs, w Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun Q _ ↦ ?_
      unfold w
      nlinarith [mul_nonneg (hv Q) (sub_nonneg.mpr (hv1 Q))]
    calc
      _ ≤ (2 * ∑ Q ∈ Qs, w Q) * R ^ (h : ℝ) :=
        mul_le_mul_of_nonneg_right hle hP.le
      _ ≤ 2 * C := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsumw (by norm_num)
      _ ≤ C ^ 2 := by nlinarith
  refine ⟨w, fun Q _ ↦ mul_nonneg (by norm_num) (hv Q), hsumw, hsumw2, ?_⟩
  have hsingle : ∀ Q ∈ Qs, |f Q []| ≤ v Q * A Q + ε := by
    intro Q hQ
    by_cases hs : Q ∈ s
    · unfold v
      rw [if_pos hs]
      exact (hlevel Q hs).1.trans (le_add_of_nonneg_right hε.le)
    · have hle : |f Q []| ≤ ε :=
        le_of_not_gt fun h ↦ hs (Finset.mem_filter.mpr ⟨hQ, h⟩)
      exact hle.trans (le_add_of_nonneg_left (mul_nonneg (hv Q) (hA Q)))
  have htotal : L ≤ (∑ Q ∈ Qs, v Q * A Q) + (Qs.card : ℝ) * ε := by
    rw [hsum] at hmain
    refine hmain.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hle := Finset.sum_le_sum hsingle
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
    exact hle
  have hsmall' : (Qs.card : ℝ) * ε ≤ L / 2 := by
    have hle : 2 * (Qs.card : ℝ) * τ ≤ L ^ 2 * R :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg _)) hτ.le).trans hsmall
    unfold ε
    field_simp
    <;> nlinarith
  calc
    L ≤ 2 * ∑ Q ∈ Qs, v Q * A Q := by linarith
    _ = ∑ Q ∈ Qs, ∑ ω : Fin n, w Q * |f Q (e ω).val| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      unfold A w
      rw [← mul_assoc, Finset.mul_sum]
    _ = ∑ ω : Fin n, ∑ Q ∈ Qs, w Q * |f Q (e ω).val| := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [hind]

private theorem moment_localization {m k h : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (coord : Fin m)
    (φ : ℕ → E k → ℝ) (hφ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
    (hh : h ≤ k) (cols : Fin h ↪ Fin k)
    (rows : ℕ → Fin (h + 1) → E k → ℝ)
    (hrows : ∀ q d, Measurable (rows q d) ∧ ∀ y, |rows q d y| ≤ 1)
    (κ : ℝ) (hκ : 0 < κ)
    (S S' : ℕ → Set (Mat k m × E m))
    (hS : ∀ q, MeasurableSet (S q)) (hS' : ∀ q, MeasurableSet (S' q))
    (hsub : ∀ q, S' q ⊆ S q)
    (lb : ℕ → ℝ) (hlb : IsInvSubpower ctx.ℓ lb)
    (hmass : IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (S' q)).toReal))
    (hgood : ∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |ctx.bandJ q (coord :: b) (φ q) p| ∧
      lb q ≤ |(minorMatrix ctx q b coord cols (rows q) p).det|)
    (haug : h < k → ∀ᶠ q in atTop, ∀ ψ : E k → ℝ,
      Measurable ψ → (∀ y, |ψ y| ≤ 1) →
      ∀ e : Fin k, (∀ d, cols d ≠ e) →
      ctx.Λ q (S q ∩ {p | (ctx.ℓ q) ^ κ ≤
        |(augMinorMatrix ctx q b coord cols (rows q) ψ e p).det|}) ≤
          ENNReal.ofReal ((ctx.ℓ q) ^ κ))
    (ρ : ℝ) (hρ : 0 < ρ) (hρκ : ((k : ℝ) + 1) * ρ < κ / 2)
    (r : ℕ → ℕ)
    (hlo : ∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q))
    (hhi : ∀ q, momentSide (r q) ≤ 2 * (ctx.ℓ q) ^ ρ) :
    momentLocalization ctx (coord :: b) h r S' lb := by
  classical
  obtain ⟨n, C, hC, hfamily⟩ :=
    moment_pointwise_family ctx b coord φ hφ hh cols rows hrows
  choose wt hwt hpoint using fun q ↦ hfamily q (r q)
  let chart := matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o
  let I := fun q ↦ Fin n × ↥(momentCubes ctx (r q)) × Fin k
  let ψ := fun q (a : I q) ↦
    Set.indicator (horizCube (r q) a.2.1.val) (wt q a.1 a.2.1.val)
  let Bad := fun q (a : I q) ↦
    if h < k ∧ ∀ d, cols d ≠ a.2.2 then
      S q ∩ {p | (ctx.ℓ q) ^ κ ≤
        |(augMinorMatrix ctx q b coord cols (rows q) (ψ q a) a.2.2 p).det|}
    else ∅
  let U := fun q ↦ (⋃ a : I q, Bad q a) ∪ chartᶜ
  let T := fun q ↦ S' q \ toMeasurable (ctx.Λ q) (U q)
  have hT : ∀ q, MeasurableSet (T q) := fun q ↦
    (hS' q).diff (measurableSet_toMeasurable _ _)
  have hTS : ∀ q, T q ⊆ S' q := fun _ ↦ diff_subset
  have hTU : ∀ q, ∀ p ∈ T q, p ∉ U q := by
    intro q p hp hpu
    exact hp.2 (subset_toMeasurable _ _ hpu)
  have hchart : ∀ q, T q ⊆ chart := by
    intro q p hp
    by_contra hn
    exact hTU q p hp (Or.inr hn)
  have hψ : ∀ q (a : I q), Measurable (ψ q a) ∧ ∀ y, |ψ q a y| ≤ 1 := by
    intro q a
    have hw := hwt q a.1 a.2.1.val a.2.1.property
    refine ⟨hw.1.indicator (measurableSet_horizCube _ _), fun y ↦ ?_⟩
    by_cases hy : y ∈ horizCube (r q) a.2.1.val
    · simpa only [ψ, Set.indicator_of_mem hy] using hw.2 y
    · simp [ψ, Set.indicator_of_notMem hy]
  have hbad : ∀ᶠ q in atTop, ∀ a : I q,
      ctx.Λ q (Bad q a) ≤ ENNReal.ofReal ((ctx.ℓ q) ^ κ) := by
    by_cases hlt : h < k
    · filter_upwards [haug hlt] with q hq
      intro a
      unfold Bad
      split
      · rename_i ha
        exact hq (ψ q a) (hψ q a).1 (hψ q a).2 a.2.2 ha.2
      · simp
    · exact Eventually.of_forall fun q a ↦ by simp [Bad, hlt]
  have hsize := moment_exception_size ctx hρκ r hlo
    (show 0 ≤ (n : ℝ) * k by positivity)
  have hU : ∀ᶠ q in atTop,
      ctx.Λ q (U q) ≤ ENNReal.ofReal ((ctx.ℓ q) ^ (κ / 2)) := by
    filter_upwards [hbad, hsize] with q hb hs
    have hx := (ctx.hℓ_pos q).1
    have hcard : (Fintype.card (I q) : ℝ) =
        (n : ℝ) * k * ((momentCubes ctx (r q)).card : ℝ) := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
        Nat.cast_mul]
      ring
    have hnull : ctx.Λ q chartᶜ = 0 := moment_chart_null ctx q
    calc
      ctx.Λ q (U q) ≤ ctx.Λ q (⋃ a : I q, Bad q a) + ctx.Λ q chartᶜ :=
        measure_union_le _ _
      _ = ctx.Λ q (⋃ a : I q, Bad q a) := by rw [hnull, add_zero]
      _ ≤ ENNReal.ofReal ((Fintype.card (I q) : ℝ) * (ctx.ℓ q) ^ κ) :=
        moment_finite_cover (ctx.Λ q) _ (Bad q) Subset.rfl hb
      _ ≤ ENNReal.ofReal ((ctx.ℓ q) ^ (κ / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hcard]
        exact hs.trans (mul_le_of_le_one_right
          (Real.rpow_nonneg hx.le _) (momentSide_le_one _))
  have hmassT := moment_remove_small ctx S' U hmass
    (show 0 < κ / 2 by positivity) hU
  refine ⟨T, n, wt, fun _ ↦ C, hT, hTS, hchart, hmassT,
    IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C, fun _ ↦ hC.le, hwt, ?_⟩
  have herr := moment_exception_size ctx hρκ r hlo hC.le
  filter_upwards [hgood, herr, hlb (κ / 4) (by positivity)] with q hg he hl
  intro p hp
  have hps : p ∈ S q := hsub q (hTS q hp)
  have hx := (ctx.hℓ_pos q).1
  have hL := (Real.rpow_pos_of_pos hx (κ / 4)).trans_le hl
  have hsq : (ctx.ℓ q) ^ (κ / 2) ≤ lb q ^ 2 := by
    have hl' := pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hl 2
    rw [moment_two_powers hx, show 2 * (κ / 4) = κ / 2 by ring] at hl'
    exact hl'
  refine hpoint q p (lb q) ((ctx.ℓ q) ^ κ) hL (Real.rpow_pos_of_pos hx _)
    (hg p hps).1 (hg p hps).2
    (he.trans (mul_le_mul_of_nonneg_right hsq (momentSide_pos _).le)) ?_
  intro hlt ω Q hQ e hd
  let a : I q := (ω, ⟨Q, hQ⟩, e)
  apply lt_of_not_ge
  intro hge
  apply hTU q p hp
  apply Or.inl
  apply mem_iUnion.mpr
  refine ⟨a, ?_⟩
  have ha : h < k ∧ ∀ d, cols d ≠ a.2.2 := ⟨hlt, hd⟩
  rw [show Bad q a = _ from if_pos ha]
  exact ⟨hps, hge⟩

private theorem moment_rectangle_mass {k m : ℕ}
    (μ : Measure (Z k m)) (s : Set (Z k m))
    {R H C D : ℝ} (hR : 0 < R) (hRH : R ≤ H) (hC : 0 ≤ C)
    (hμ : BallBoundAt μ D C R) (y : E k) (z : E m)
    (hy : ∀ x ∈ s, ∀ i, |x.1 i - y i| ≤ R)
    (hz : ∀ x ∈ s, ∀ i, |x.2 i - z i| ≤ H) :
    μ s ≤ ENNReal.ofReal
      ((3 * ((k : ℝ) + 1)) ^ k *
        ((3 * ((m : ℝ) + 1) * (H / R)) ^ m * (C * R ^ D))) := by
  let a := R / ((k : ℝ) + 1)
  let b := R / ((m : ℝ) + 1)
  let f : Z k m → Fin k → ℝ := fun x i ↦ x.1 i - y i
  let g : Z k m → Fin m → ℝ := fun x i ↦ x.2 i - z i
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have haR : a ≤ R := div_le_self hR.le (by simp)
  have hbR : b ≤ R := div_le_self hR.le (by simp)
  have hH := hR.trans_le hRH
  have hB : 0 ≤ C * R ^ D := by positivity
  have hcell : ∀ u : Set (Z k m), u ⊆ s →
      (∀ p ∈ u, ∀ p' ∈ u, ∀ i, |f p' i - f p i| ≤ a) →
      μ u ≤ ENNReal.ofReal
        ((3 * ((m : ℝ) + 1) * (H / R)) ^ m * (C * R ^ D)) := by
    intro u hu hfu
    have hsmall : ∀ v : Set (Z k m), v ⊆ u →
        (∀ p ∈ v, ∀ p' ∈ v, ∀ i, |g p' i - g p i| ≤ b) →
        μ v ≤ ENNReal.ofReal (C * R ^ D) := by
      intro v hv hgv
      rcases v.eq_empty_or_nonempty with hv0 | ⟨p, hp⟩
      · simp [hv0]
      refine (measure_mono ?_).trans (hμ p)
      intro p' hp'
      change max (dist p'.1 p.1) (dist p'.2 p.2) ≤ R
      rw [dist_eq_norm, dist_eq_norm]
      apply max_le
      · have hcoord : ∀ i, |(p'.1 - p.1) i| ≤ a := by
          intro i
          have h := hfu p (hv hp) p' (hv hp') i
          change |p'.1 i - y i - (p.1 i - y i)| ≤ a at h
          rwa [sub_sub_sub_cancel_right] at h
        refine (moment_norm_le _ ha.le hcoord).trans ?_
        unfold a
        rw [mul_div_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)]
      · have hcoord : ∀ i, |(p'.2 - p.2) i| ≤ b := by
          intro i
          have h := hgv p hp p' hp' i
          change |p'.2 i - z i - (p.2 i - z i)| ≤ b at h
          rwa [sub_sub_sub_cancel_right] at h
        refine (moment_norm_le _ hb.le hcoord).trans ?_
        unfold b
        rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
    have hg := moment_grid μ u g hb (hbR.trans hRH) hB
      (fun x hx ↦ hz x (hu hx)) hsmall
    have he : 3 * (H / b) = 3 * ((m : ℝ) + 1) * (H / R) := by
      unfold b
      field_simp
    simpa only [Fintype.card_fin, he] using hg
  have hg := moment_grid μ s f ha haR
    (show 0 ≤ (3 * ((m : ℝ) + 1) * (H / R)) ^ m * (C * R ^ D) by positivity)
    hy hcell
  have he : R / a = (k : ℝ) + 1 := by
    unfold a
    field_simp
  simpa only [Fintype.card_fin, he] using hg

private theorem moment_shell_series {X : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (s : ℕ → Set X) (m : ℕ)
    {D Z : ℝ} (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hs : ∀ n : ℕ, μ (s n) ≤ ENNReal.ofReal (Z * ((2 : ℝ) ^ n) ^ m))
    (hf : ∀ x, f x = 0 ∨ ∃ n : ℕ, x ∈ s n ∧
      |f x| ≤ D * (((2 : ℝ) ^ n) ^ (m + 1))⁻¹) :
    |∫ x, f x ∂μ| ≤ 2 * D * Z := by
  classical
  let V := fun n ↦ toMeasurable μ (s n)
  let B := fun n : ℕ ↦ D * (((2 : ℝ) ^ n) ^ (m + 1))⁻¹
  let g := fun n : ℕ ↦ (V n).indicator (fun _ ↦ ENNReal.ofReal (B n))
  have hV : ∀ n, MeasurableSet (V n) := fun _ ↦ measurableSet_toMeasurable _ _
  have hB : ∀ n, 0 ≤ B n := by
    intro n
    unfold B
    positivity
  have hg : ∀ n, Measurable (g n) := fun n ↦
    measurable_const.indicator (hV n)
  have hdom : ∀ x, ENNReal.ofReal |f x| ≤ ∑' n, g n x := by
    intro x
    rcases hf x with hx | ⟨n, hx, hn⟩
    · simp [hx]
    · refine le_trans ?_ (ENNReal.le_tsum (f := fun n ↦ g n x) n)
      have hx' : x ∈ V n := subset_toMeasurable _ _ hx
      unfold g
      rw [Set.indicator_of_mem hx']
      exact ENNReal.ofReal_le_ofReal hn
  have hterm : ∀ n : ℕ, ∫⁻ x, g n x ∂μ ≤
      ENNReal.ofReal (D * Z) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hmass : μ (V n) ≤ ENNReal.ofReal (Z * ((2 : ℝ) ^ n) ^ m) := by
      unfold V
      rw [measure_toMeasurable]
      exact hs n
    calc
      (∫⁻ x, g n x ∂μ) = ENNReal.ofReal (B n) * μ (V n) := by
        unfold g
        rw [lintegral_indicator (hV n), lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (B n) * ENNReal.ofReal (Z * ((2 : ℝ) ^ n) ^ m) :=
        mul_le_mul_right hmass _
      _ = ENNReal.ofReal (D * Z) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_mul (hB n),
          ← ENNReal.ofReal_mul (mul_nonneg hD hZ)]
        congr 1
        unfold B
        rw [pow_succ ((2 : ℝ) ^ n) m, div_pow, one_pow]
        field_simp
  have hgeo : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) =
      ENNReal.ofReal 2 := by
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) < 1 := by norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg h0 n)
      (summable_geometric_of_lt_one h0 h1), tsum_geometric_of_lt_one h0 h1]
    norm_num
  by_cases hint : Integrable f μ
  · have hnorm : ENNReal.ofReal |∫ x, f x ∂μ| ≤
        ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
      simp only [← Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)).trans_eq
        (ofReal_integral_eq_lintegral_ofReal hint.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _))
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * D * Z)).mp
    calc
      ENNReal.ofReal |∫ x, f x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x| ∂μ := hnorm
      _ ≤ ∫⁻ x, ∑' n, g n x ∂μ := lintegral_mono hdom
      _ = ∑' n, ∫⁻ x, g n x ∂μ :=
        lintegral_tsum fun n ↦ (hg n).aemeasurable
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (D * Z) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * D * Z) := by
        rw [ENNReal.tsum_mul_left, hgeo,
          ← ENNReal.ofReal_mul (mul_nonneg hD hZ)]
        congr 1
        ring
  · rw [integral_undef hint, abs_zero]
    positivity

private theorem moment_coarse_algebra {m d : ℕ} {t R : ℝ}
    (hR : 0 < R) (hRt : R ≤ t)
    {C Y Z M : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (D : ℝ) :
    2 * (C * t ^ (-(m : ℝ) - (d : ℝ))) *
        (Y * ((Z * (t / R)) ^ m * (M * R ^ D))) ≤
      2 * C * Y * Z ^ m * M * R ^ (D - (m : ℝ) - (d : ℝ)) := by
  have ht := hR.trans_le hRt
  have he : t ^ (-(m : ℝ) - (d : ℝ)) * (t / R) ^ m * R ^ D =
      R ^ (D - (m : ℝ)) / t ^ d := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_sub hR, Real.rpow_natCast, div_pow]
    field_simp
  calc
    2 * (C * t ^ (-(m : ℝ) - (d : ℝ))) *
        (Y * ((Z * (t / R)) ^ m * (M * R ^ D))) =
        2 * C * Y * Z ^ m * M *
          (t ^ (-(m : ℝ) - (d : ℝ)) * (t / R) ^ m * R ^ D) := by
            rw [mul_pow]
            ring
    _ = 2 * C * Y * Z ^ m * M * (R ^ (D - (m : ℝ)) / t ^ d) := by rw [he]
    _ ≤ 2 * C * Y * Z ^ m * M * (R ^ (D - (m : ℝ)) / R ^ d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hR.le _)
        (pow_pos hR _) (pow_le_pow_left₀ hR.le hRt _)
    _ = 2 * C * Y * Z ^ m * M * R ^ (D - (m : ℝ) - (d : ℝ)) := by
      rw [Real.rpow_sub hR (D - (m : ℝ)) (d : ℝ), Real.rpow_natCast]

private theorem moment_coarse_bound {m k : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (hb : 1 ≤ b.length) :
    ∃ K : ℕ → ℝ, IsSubpower ctx.ℓ K ∧ (∀ q, 0 ≤ K q) ∧
      ∀ᶠ q in atTop, ∀ r : ℕ, r ≤ ctx.jMax q →
        ∀ j : ℕ, j < r →
        ∀ wt : (Fin k → ℤ) → E k → ℝ,
        (∀ Q ∈ momentCubes ctx r, Measurable (wt Q) ∧ ∀ y, |wt Q y| ≤ 1) →
        ∀ Q ∈ momentCubes ctx r,
        ∀ p ∈ matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o,
          |momentBand ctx q b r j wt Q p| ≤
            K q * momentSide r ^ (ctx.D - (m : ℝ) - (b.length : ℝ)) := by
  obtain ⟨C, hC, hdecay⟩ := ctx.part.decay b.length (m + 1)
  let L := 2 + (k : ℝ) * ctx.B_chart
  let Y := (3 * ((k : ℝ) + 1)) ^ k
  let Z := 3 * ((m : ℝ) + 1) * L
  let K₀ := 2 * C * Y * Z ^ m
  let K := fun q ↦ K₀ * ctx.C_μ q
  have hchart := ctx.hB_chart
  have hL : 1 ≤ L := by
    unfold L
    have : 0 ≤ (k : ℝ) * ctx.B_chart := by positivity
    linarith
  have hL0 := zero_le_one.trans hL
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
  have hK : IsSubpower ctx.ℓ K :=
    IsSubpower.mul ctx.hℓ_pos (Eventually.of_forall fun _ ↦ hK₀)
      (Eventually.of_forall fun q ↦ (ctx.h_nn q).2.2.1)
      (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero K₀) ctx.h_sub.2.2.1
  refine ⟨K, hK, fun q ↦ mul_nonneg hK₀ (ctx.h_nn q).2.2.1,
    Eventually.of_forall ?_⟩
  intro q r hr j hj wt hwt Q hQ p hp
  haveI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  let R := momentSide r
  let t := momentSide j
  let y := horizCenter r Q
  let z := p.2 + Matrix.toEuclideanLin p.1 y
  let ψ := Set.indicator (horizCube r Q) (wt Q)
  have hR : 0 < R := momentSide_pos r
  have ht : 0 < t := momentSide_pos j
  have hRt : R ≤ t := momentSide_antitone hj.le
  have hM := (ctx.h_nn q).2.2.1
  have hμ : BallBoundAt (ctx.μ q) ctx.D (ctx.C_μ q) R :=
    (ctx.h_fin q r ((ctx.jMax_spec q r).mp hr)).1
  have hψm : Measurable ψ :=
    (hwt Q hQ).1.indicator (measurableSet_horizCube _ _)
  have hψb : ∀ v, |ψ v| ≤ 1 := by
    intro v
    by_cases hv : v ∈ horizCube r Q
    · simpa only [ψ, Set.indicator_of_mem hv] using (hwt Q hQ).2 v
    · simp [ψ, Set.indicator_of_notMem hv]
  obtain ⟨g, hg, hgnorm, hgrepr⟩ := moment_kernel_repr ctx.part j (ctx.μ q) b
  let f := fun x : SparseCovers.Z k m ↦ ψ x.1 * g (p.2 - PA p.1 x)
  let D := C * t ^ (-(m : ℝ) - (b.length : ℝ))
  let W := Y * ((Z * (t / R)) ^ m * (ctx.C_μ q * R ^ ctx.D))
  let s := fun n : ℕ ↦ {x : SparseCovers.Z k m |
    x.1 ∈ horizCube r Q ∧ ‖p.2 - PA p.1 x‖ ≤ (2 : ℝ) ^ (n + 1) * t}
  have hD : 0 ≤ D := by unfold D; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hrep : momentBand ctx q b r j wt Q p = ∫ x, f x ∂(ctx.μ q) :=
    hgrepr ψ hψm ⟨1, Eventually.of_forall fun x ↦ hψb x.1⟩ p
  have hs : ∀ n : ℕ, ctx.μ q (s n) ≤
      ENNReal.ofReal (W * ((2 : ℝ) ^ n) ^ m) := by
    intro n
    let H := (2 : ℝ) ^ n * t * L
    have htwo : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ht' : t ≤ (2 : ℝ) ^ n * t := le_mul_of_one_le_left ht.le htwo
    have hRH : R ≤ H :=
      hRt.trans (ht'.trans (le_mul_of_one_le_right (by positivity) hL))
    have hy : ∀ x ∈ s n, ∀ i, |x.1 i - y i| ≤ R :=
      fun x hx i ↦ moment_cube_radius r Q hx.1 i
    have hz : ∀ x ∈ s n, ∀ a, |x.2 a - z a| ≤ H := by
      intro x hx a
      have h1 := (moment_coord_le (p.2 - PA p.1 x) a).trans hx.2
      change |p.2 a - (x.2 a - (∑ i, p.1 a i * x.1 i))| ≤
        (2 : ℝ) ^ (n + 1) * t at h1
      have h2 : |(∑ i, p.1 a i * x.1 i) - ∑ i, p.1 a i * y i| ≤
          (k : ℝ) * (ctx.B_chart * R) := by
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ i, (p.1 a i * x.1 i - p.1 a i * y i)| ≤
              ∑ i, |p.1 a i * x.1 i - p.1 a i * y i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin k, ctx.B_chart * R := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← mul_sub, abs_mul]
            exact mul_le_mul (hp.1 a i) (hy x hx i) (abs_nonneg _) hchart.le
          _ = (k : ℝ) * (ctx.B_chart * R) := by simp [nsmul_eq_mul]
      have h3 : (k : ℝ) * (ctx.B_chart * R) ≤
          (k : ℝ) * (ctx.B_chart * ((2 : ℝ) ^ n * t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hRt.trans ht') hchart.le) (Nat.cast_nonneg _)
      obtain ⟨h11, h12⟩ := abs_le.mp h1
      obtain ⟨h21, h22⟩ := abs_le.mp h2
      rw [pow_succ] at h11 h12
      change |x.2 a - (p.2 a + (∑ i, p.1 a i * y i))| ≤
        (2 : ℝ) ^ n * t * (2 + (k : ℝ) * ctx.B_chart)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrect := moment_rectangle_mass (ctx.μ q) (s n)
      hR hRH hM hμ y z hy hz
    refine hrect.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have he : 3 * ((m : ℝ) + 1) * (H / R) =
        Z * (t / R) * (2 : ℝ) ^ n := by
      unfold Z H
      ring
    rw [he, mul_pow (Z * (t / R)) ((2 : ℝ) ^ n)]
    unfold W Y
    ring
  have hf : ∀ x, f x = 0 ∨ ∃ n : ℕ, x ∈ s n ∧
      |f x| ≤ D * (((2 : ℝ) ^ n) ^ (m + 1))⁻¹ := by
    intro x
    by_cases hx : x.1 ∈ horizCube r Q
    · right
      let v := p.2 - PA p.1 x
      let a := 1 + ‖v‖ / t
      have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) ht.le)
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ha (by norm_num : (1 : ℝ) < 2)
      have hv : ‖v‖ ≤ (2 : ℝ) ^ (n + 1) * t := by
        apply (div_le_iff₀ ht).mp
        exact (show ‖v‖ / t ≤ a by unfold a; linarith).trans hn'.le
      refine ⟨n, ⟨hx, hv⟩, ?_⟩
      have hgv : |g v| ≤ ‖iteratedFDeriv ℝ b.length (ctx.part.kernel j) v‖ := by
        have hn := hgnorm 0 v
        rw [norm_iteratedFDeriv_zero, Nat.zero_add, Real.norm_eq_abs] at hn
        exact hn
      have hdec : ‖iteratedFDeriv ℝ b.length (ctx.part.kernel j) v‖ ≤
          D * a ^ (-((m + 1 : ℕ) : ℝ)) := hdecay j v
      have hpow : a ^ (-((m + 1 : ℕ) : ℝ)) ≤
          (((2 : ℝ) ^ n) ^ (m + 1))⁻¹ := by
        rw [Real.rpow_neg (zero_le_one.trans ha), Real.rpow_natCast,
          ← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hn _)
      calc
        |f x| = |ψ x.1| * |g v| := abs_mul _ _
        _ ≤ |g v| := mul_le_of_le_one_left (abs_nonneg _) (hψb _)
        _ ≤ D * a ^ (-((m + 1 : ℕ) : ℝ)) := hgv.trans hdec
        _ ≤ D * (((2 : ℝ) ^ n) ^ (m + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow hD
    · left
      unfold f ψ
      rw [Set.indicator_of_notMem hx, zero_mul]
  rw [hrep]
  exact (moment_shell_series (ctx.μ q) f s m hD hW hs hf).trans
    (moment_coarse_algebra (m := m) (d := b.length) hR hRt
      hC.le hY hZ hM ctx.D)

private theorem moment_shear_algebra {m k : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (C A F U : ℝ) :
    C * ((A * F * t ^ (ctx.B_out - (m : ℝ) - ctx.θ) *
        ((t / R) ^ (m * k) * t ^ m)) / ((t / R) ^ (m * k) * t ^ m)) *
        U ^ 2 * t ^ (ctx.D - (m : ℝ) - 2 * (b.length : ℝ)) =
      (C * A * U ^ 2) * (F * t ^ (2 * (ctx.α - (b.length : ℝ)))) := by
  have hv : (t / R) ^ (m * k) * t ^ m ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ hv]
  have he : 2 * (ctx.α - (b.length : ℝ)) =
      (ctx.B_out - (m : ℝ) - ctx.θ) +
        (ctx.D - (m : ℝ) - 2 * (b.length : ℝ)) := by
    unfold Sec2Data.α
    ring
  rw [he, Real.rpow_add ht]
  ring

private theorem moment_shear_subpower {m k : ℕ} (ctx : Sec2Data m k)
    {A : ℕ → ℝ} (hA : IsSubpower ctx.ℓ A) (hA0 : ∀ q, 0 ≤ A q)
    {C : ℝ} (hC : 0 < C) :
    IsSubpower ctx.ℓ
      (fun q ↦ C * A q * (ctx.C_μ q + ctx.M_μ q) ^ 2) := by
  have hU := IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero
    ctx.h_sub.2.2.1 ctx.h_sub.1
  have hU0 : ∀ᶠ q in atTop, 0 ≤ ctx.C_μ q + ctx.M_μ q :=
    Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.1 (ctx.h_nn q).1
  have hUU := IsSubpower.mul ctx.hℓ_pos hU0 hU0 hU hU
  have hCA := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall fun _ ↦ hC.le) (Eventually.of_forall hA0)
    (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C) hA
  have hCA0 : ∀ᶠ q in atTop, 0 ≤ C * A q :=
    Eventually.of_forall fun q ↦ mul_nonneg hC.le (hA0 q)
  have hUU0 : ∀ᶠ q in atTop,
      0 ≤ (ctx.C_μ q + ctx.M_μ q) * (ctx.C_μ q + ctx.M_μ q) :=
    Eventually.of_forall fun q ↦ mul_self_nonneg _
  simpa only [sq] using IsSubpower.mul ctx.hℓ_pos hCA0 hUU0 hCA hUU

private theorem moment_square_bound {m k h : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (c : ℝ)
    (S T : ℕ → Set (Mat k m × E m))
    (hbox : momentBoxControl ctx h c S)
    (hT : ∀ q, MeasurableSet (T q)) (hTS : ∀ q, T q ⊆ S q)
    (hchart : ∀ q, T q ⊆ matBox k m ctx.B_chart ×ˢ Metric.closedBall 0 ctx.R_o)
    (r : ℕ → ℕ) (ρ δ : ℝ)
    (hlo : ∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q))
    (hhi : ∀ᶠ q in atTop, momentSide (r q) ≤ (ctx.ℓ q) ^ (ρ / 2))
    (hg : 0 < ctx.α - (b.length : ℝ))
    (hδg : 3 * δ ≤ ρ * (ctx.α - (b.length : ℝ)))
    (hδc : ρ * (h : ℝ) + 3 * δ ≤ c * (ctx.α - (b.length : ℝ))) :
    ∃ G : ℕ → ℝ, IsSubpower ctx.ℓ G ∧ (∀ q, 0 ≤ G q) ∧
      ∀ᶠ q in atTop, ∀ j : ℕ, r q ≤ j → j ≤ ctx.jMax q →
        ∀ wt : (Fin k → ℤ) → E k → ℝ,
        (∀ Q ∈ momentCubes ctx (r q), Measurable (wt Q) ∧ ∀ y, |wt Q y| ≤ 1) →
        ∫⁻ p in T q, ENNReal.ofReal (momentEnergy ctx q b (r q) j wt p) ∂(ctx.Λ q) ≤
          ENNReal.ofReal
            (G q * (momentSide (r q) ^ (h : ℝ) * ((ctx.ℓ q) ^ δ) ^ 3)) := by
  obtain ⟨A, hA, hA0, hboxes⟩ := hbox
  obtain ⟨C, hC, hshear⟩ := ctx.hBand.sheared_box_sq
    ctx.B_chart ctx.R_s ctx.R_o ctx.hB_chart ctx.hR_s ctx.hR_o b ctx.D
  let G := fun q ↦ C * A q * (ctx.C_μ q + ctx.M_μ q) ^ 2
  have hG0 : ∀ q, 0 ≤ G q := fun q ↦
    mul_nonneg (mul_nonneg hC.le (hA0 q)) (sq_nonneg _)
  refine ⟨G, moment_shear_subpower ctx hA hA0 hC, hG0, ?_⟩
  filter_upwards [hboxes, hhi] with q hq hrq
  intro j hrj hj wt hwt
  let F := momentFactor h (ctx.ℓ q) c (r q) j
  let V := (momentSide j / momentSide (r q)) ^ (m * k) * momentSide j ^ m
  let B := A q * F * momentSide j ^ (ctx.B_out - (m : ℝ) - ctx.θ) * V
  have ht := momentSide_pos j
  have hR := momentSide_pos (r q)
  have hF : 0 < F := momentFactor_pos _ _ _ _ _
  have hV : 0 < V := by
    unfold V
    positivity
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hA0 q) hF.le) (Real.rpow_nonneg ht.le _)) hV.le
  have hmass : ∀ Q ∈ momentCubes ctx (r q), ∀ (A₀ : Mat k m) (v₀ : E m),
      ctx.Λ q (T q ∩ {p | ‖p.1 - A₀‖ ≤ momentSide j / momentSide (r q) ∧
        ‖p.2 + Matrix.toEuclideanLin p.1 (horizCenter (r q) Q) - v₀‖ ≤ momentSide j}) ≤
        ENNReal.ofReal B := by
    intro Q hQ A₀ v₀
    exact (measure_mono (inter_subset_inter (hTS q) Subset.rfl)).trans
      (hq (r q) j hrj hj Q hQ A₀ v₀)
  have hs := hshear (r q) j hrj (momentCubes ctx (r q)) wt
    (ctx.μ q) (ctx.ξ q) (ctx.ν q) (ctx.M_μ q) (ctx.C_μ q) B (T q)
    (ctx.h_nn q).1 (ctx.h_nn q).2.2.1 hB
    (hT q) (hchart q) (ctx.h_supp q).1 (ctx.h_supp q).2.1
    (ctx.h_fin q j ((ctx.jMax_spec q j).mp hj)).1 hwt hmass
  have hpow := moment_factor_estimate (h := h)
    (ctx.hℓ_pos q).1 (ctx.hℓ_pos q).2 hrj (hlo q) hrq hg hδg hδc
  calc
    (∫⁻ p in T q, ENNReal.ofReal (momentEnergy ctx q b (r q) j wt p) ∂(ctx.Λ q))
        = ∫⁻ p in T q, ∑ Q ∈ momentCubes ctx (r q),
            ENNReal.ofReal ((momentBand ctx q b (r q) j wt Q p) ^ 2) ∂(ctx.Λ q) := by
              apply lintegral_congr
              intro p
              unfold momentEnergy
              exact ENNReal.ofReal_sum_of_nonneg (fun Q _ ↦ sq_nonneg _)
    _ ≤ ENNReal.ofReal (C * (B / V) * (ctx.C_μ q + ctx.M_μ q) ^ 2 *
        momentSide j ^ (ctx.D - (m : ℝ) - 2 * (b.length : ℝ))) := hs
    _ = ENNReal.ofReal
        (G q * (F * momentSide j ^ (2 * (ctx.α - (b.length : ℝ))))) := by
          unfold B V G
          rw [moment_shear_algebra ctx b ht hR]
    _ ≤ ENNReal.ofReal
        (G q * (momentSide (r q) ^ (h : ℝ) * ((ctx.ℓ q) ^ δ) ^ 3)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (hG0 q))

private theorem moment_smooth_partial {m k : ℕ}
    {f : Mat k m × E m → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (b : OutputMultiIndex m) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPartialU b f) := by
  induction b with
  | nil => exact hf
  | cons i b ih =>
    have heq : partialU i (iterPartialU b f) =
        fun p ↦ fderiv ℝ (iterPartialU b f) p
          ((0 : Mat k m), EuclideanSpace.single i (1 : ℝ)) := by
      funext p
      have hc : HasFDerivAt (fun _ : E m ↦ p.1)
          (0 : E m →L[ℝ] Mat k m) p.2 := hasFDerivAt_const _ _
      have hi : HasFDerivAt (fun u : E m ↦ u)
          (ContinuousLinearMap.id ℝ (E m)) p.2 := hasFDerivAt_id _
      have hd := (ih.differentiable (by simp) p).hasFDerivAt
      have hcomp : HasFDerivAt (fun u : E m ↦ iterPartialU b f (p.1, u))
          ((fderiv ℝ (iterPartialU b f) p).comp
            ((0 : E m →L[ℝ] Mat k m).prod (ContinuousLinearMap.id ℝ (E m)))) p.2 :=
        hd.comp p.2 (hc.prodMk hi)
      unfold partialU
      rw [hcomp.fderiv]
      rfl
    rw [iterPartialU, heq]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem moment_energy_measurable {m k : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (r j : ℕ)
    (wt : (Fin k → ℤ) → E k → ℝ)
    (hwt : ∀ Q ∈ momentCubes ctx r, Measurable (wt Q) ∧ ∀ y, |wt Q y| ≤ 1) :
    Measurable (momentEnergy ctx q b r j wt) := by
  haveI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  have hm : ∀ Q ∈ momentCubes ctx r, Measurable (momentBand ctx q b r j wt Q) := by
    intro Q hQ
    have hψ := (hwt Q hQ).1.indicator (measurableSet_horizCube r Q)
    have hψb : ∃ M : ℝ, ∀ y, |Set.indicator (horizCube r Q) (wt Q) y| ≤ M := by
      refine ⟨1, fun y ↦ ?_⟩
      by_cases hy : y ∈ horizCube r Q
      · simpa [Set.indicator, hy] using (hwt Q hQ).2 y
      · simp [Set.indicator, hy]
    have hs := contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q)
      (ctx.h_supp q).1 hψ hψb
    have hc : Continuous (fun p : (Fin m → Fin k → ℝ) × E m ↦
        momentBand ctx q b r j wt Q (p.1, p.2)) :=
      (moment_smooth_partial hs b).continuous
    exact hc.measurable
  unfold momentEnergy
  exact Finset.measurable_sum _ fun Q hQ ↦ (hm Q hQ).pow_const 2

private theorem moment_good_point {X ι : Type} [MeasurableSpace X]
    [Fintype ι] (μ : Measure X) (T : Set X) (hT : MeasurableSet T)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    {P u A : ℝ} (hP : 0 < P) (hu : 0 < u) (hA : 0 ≤ A)
    (hsq : ∀ i, ∫⁻ p in T, ENNReal.ofReal (f i p) ∂μ ≤
      ENNReal.ofReal (A * (P * u ^ 3)))
    (hlarge : (Fintype.card ι : ℝ) * A * u < (μ T).toReal) :
    ∃ p ∈ T, ∀ i, f i p < P * u ^ 2 := by
  classical
  let B := fun i ↦ T ∩ {p | P * u ^ 2 ≤ f i p}
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦
    hT.inter (measurableSet_le measurable_const (hf i))
  let x := ENNReal.ofReal (P * u ^ 2)
  have hx : x ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < P * u ^ 2)).ne'
  have hx' : x ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB : ∀ i, μ (B i) ≤ ENNReal.ofReal (A * u) := by
    intro i
    have hmul : x * μ (B i) ≤ x * ENNReal.ofReal (A * u) := by
      calc
        x * μ (B i) = ∫⁻ _ in B i, x ∂μ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ p in B i, ENNReal.ofReal (f i p) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hBm i)] with p hp
          exact ENNReal.ofReal_le_ofReal hp.2
        _ ≤ ∫⁻ p in T, ENNReal.ofReal (f i p) ∂μ :=
          lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
        _ ≤ ENNReal.ofReal (A * (P * u ^ 3)) := hsq i
        _ = x * ENNReal.ofReal (A * u) := by
          unfold x
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ P * u ^ 2)]
          congr 1
          ring
    calc
      μ (B i) = x⁻¹ * (x * μ (B i)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hx hx', one_mul]
      _ ≤ x⁻¹ * (x * ENNReal.ofReal (A * u)) :=
        mul_le_mul_right hmul _
      _ = ENNReal.ofReal (A * u) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hx hx', one_mul]
  by_contra! hfail
  have hcover : T ⊆ ⋃ i, B i := by
    intro p hp
    obtain ⟨i, hi⟩ := hfail p hp
    exact mem_iUnion.mpr ⟨i, hp, hi⟩
  have htotal : μ T ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * A * u) := by
    calc
      μ T ≤ μ (⋃ i, B i) := measure_mono hcover
      _ ≤ ∑' i, μ (B i) := measure_iUnion_le _
      _ = ∑ i, μ (B i) := tsum_fintype _
      _ ≤ ∑ _i : ι, ENNReal.ofReal (A * u) :=
        Finset.sum_le_sum fun i _ ↦ hB i
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * A * u) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_assoc (Fintype.card ι : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact (not_lt_of_ge hreal) hlarge

private theorem moment_weighted_estimate {ι : Type} (s : Finset ι)
    (w f : ι → ℝ) {P u C : ℝ} (hP : 0 < P) (hu : 0 < u) (hC : 0 ≤ C)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hw1 : (∑ a ∈ s, w a) * P ≤ C)
    (hw2 : (∑ a ∈ s, (w a) ^ 2) * P ≤ C ^ 2)
    (hf : (∀ a ∈ s, |f a| ≤ P * u) ∨ (∑ a ∈ s, (f a) ^ 2) ≤ P * u ^ 2) :
    (∑ a ∈ s, w a * |f a|) ≤ C * u := by
  rcases hf with hf | hf
  · calc
      (∑ a ∈ s, w a * |f a|) ≤ ∑ a ∈ s, w a * (P * u) :=
        Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hf a ha) (hw a ha)
      _ = (∑ a ∈ s, w a) * P * u := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ C * u := mul_le_mul_of_nonneg_right hw1 hu.le
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq s w (fun a ↦ |f a|)
    simp only [sq_abs] at hcs
    have hw0 : 0 ≤ ∑ a ∈ s, (w a) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg hC hu.le)
    calc
      (∑ a ∈ s, w a * |f a|) ^ 2
          ≤ (∑ a ∈ s, (w a) ^ 2) * (∑ a ∈ s, (f a) ^ 2) := hcs
      _ ≤ (∑ a ∈ s, (w a) ^ 2) * (P * u ^ 2) :=
        mul_le_mul_of_nonneg_left hf hw0
      _ = ((∑ a ∈ s, (w a) ^ 2) * P) * u ^ 2 := by rw [mul_assoc]
      _ ≤ C ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
      _ = (C * u) ^ 2 := (mul_pow C u 2).symm

private theorem moment_sum_bands {m k h : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (b : OutputMultiIndex m) (r : ℕ)
    (wt : (Fin k → ℤ) → E k → ℝ) (p : Mat k m × E m)
    (w : (Fin k → ℤ) → ℝ) {C u : ℝ}
    (hC : 0 ≤ C) (hu : 0 < u)
    (hw : ∀ Q ∈ momentCubes ctx r, 0 ≤ w Q)
    (hw1 : (∑ Q ∈ momentCubes ctx r, w Q) * momentSide r ^ (h : ℝ) ≤ C)
    (hw2 : (∑ Q ∈ momentCubes ctx r, (w Q) ^ 2) * momentSide r ^ (h : ℝ) ≤ C ^ 2)
    (hcoarse : ∀ j : ℕ, j < r → ∀ Q ∈ momentCubes ctx r,
      |momentBand ctx q b r j wt Q p| ≤ momentSide r ^ (h : ℝ) * u)
    (hfine : ∀ j : ℕ, r ≤ j → j ≤ ctx.jMax q →
      momentEnergy ctx q b r j wt p ≤ momentSide r ^ (h : ℝ) * u ^ 2) :
    (∑ Q ∈ momentCubes ctx r,
      w Q * |ctx.bandJ q b (Set.indicator (horizCube r Q) (wt Q)) p|) ≤
      ((ctx.jMax q + 1 : ℕ) : ℝ) * (C * u) := by
  let J := Finset.range (ctx.jMax q + 1)
  have hP := Real.rpow_pos_of_pos (momentSide_pos r) (h : ℝ)
  have hsingle : ∀ j ∈ J, (∑ Q ∈ momentCubes ctx r,
      w Q * |momentBand ctx q b r j wt Q p|) ≤ C * u := by
    intro j hj
    have hj' : j ≤ ctx.jMax q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply moment_weighted_estimate (momentCubes ctx r) w
      (fun Q ↦ momentBand ctx q b r j wt Q p) hP hu hC hw hw1 hw2
    rcases lt_or_ge j r with h | h
    · exact Or.inl (hcoarse j h)
    · exact Or.inr (hfine j h hj')
  calc
    (∑ Q ∈ momentCubes ctx r,
      w Q * |ctx.bandJ q b (Set.indicator (horizCube r Q) (wt Q)) p|)
        ≤ ∑ Q ∈ momentCubes ctx r,
          w Q * ∑ j ∈ J, |momentBand ctx q b r j wt Q p| := by
            refine Finset.sum_le_sum fun Q hQ ↦ ?_
            apply mul_le_mul_of_nonneg_left _ (hw Q hQ)
            exact Finset.abs_sum_le_sum_abs
              (fun j ↦ momentBand ctx q b r j wt Q p) J
    _ = ∑ j ∈ J, ∑ Q ∈ momentCubes ctx r,
        w Q * |momentBand ctx q b r j wt Q p| := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ J, C * u := Finset.sum_le_sum hsingle
    _ = ((ctx.jMax q + 1 : ℕ) : ℝ) * (C * u) := by
      simp only [J, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem moment_count_subpower {m k : ℕ} (ctx : Sec2Data m k)
    (n : ℕ) {F : ℕ → ℝ} (hF : IsSubpower ctx.ℓ F)
    (hF0 : ∀ q, 0 ≤ F q) :
    IsSubpower ctx.ℓ
      (fun q ↦ (n : ℝ) * ((ctx.jMax q + 1 : ℕ) : ℝ) * F q) := by
  have hn := IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero (n : ℝ)
  have hJ := moment_jMax_subpower ctx
  have hNJ := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg n)
    (Eventually.of_forall fun q ↦ Nat.cast_nonneg (ctx.jMax q + 1)) hn hJ
  exact IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall fun q ↦
      mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (ctx.jMax q + 1)))
    (Eventually.of_forall hF0) hNJ hF

private theorem moment_endgame {m k h : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (hb : 1 ≤ b.length)
    (S : ℕ → Set (Mat k m × E m)) (lb : ℕ → ℝ)
    (hlb : IsInvSubpower ctx.ℓ lb)
    (c ρ δ : ℝ) (hδ : 0 < δ)
    (r : ℕ → ℕ)
    (hlo : ∀ q, (ctx.ℓ q) ^ ρ ≤ momentSide (r q))
    (hrmax : ∀ q, r q ≤ ctx.jMax q)
    (hhi : ∀ᶠ q in atTop, momentSide (r q) ≤ (ctx.ℓ q) ^ (ρ / 2))
    (hg : 0 < ctx.α - (b.length : ℝ))
    (hδg : 3 * δ ≤ ρ * (ctx.α - (b.length : ℝ)))
    (hδc : ρ * (h : ℝ) + 3 * δ ≤ c * (ctx.α - (b.length : ℝ)))
    (hd : 0 < ctx.D - (m : ℝ) - (b.length : ℝ) - (h : ℝ))
    (hδd : 2 * δ ≤ ρ / 2 * (ctx.D - (m : ℝ) - (b.length : ℝ) - (h : ℝ)))
    (hbox : momentBoxControl ctx h c S)
    (hloc : momentLocalization ctx b h r S lb) :
    False := by
  classical
  obtain ⟨T, n, wt, C, hT, hTS, hchart, hmass, hC, hC0, hwt, hmom⟩ := hloc
  obtain ⟨G, hG, hG0, hsquare⟩ := moment_square_bound ctx b c S T
    hbox hT hTS hchart r ρ δ hlo hhi hg hδg hδc
  obtain ⟨K, hK, hK0, hcoarse⟩ := moment_coarse_bound ctx b hb
  have hsmallC := moment_subpower_lt ctx
    (moment_count_subpower ctx n hC hC0) hlb hδ
  have hsmallG := moment_subpower_lt ctx
    (moment_count_subpower ctx n hG hG0) hmass hδ
  have hsmallK := moment_subpower_absorb ctx hK hδ
  have hevent : ∀ᶠ _q : ℕ in atTop, False := by
    filter_upwards [hmom, hsquare, hcoarse, hsmallC, hsmallG, hsmallK, hhi]
      with q hmoment hsq hco hClt hGlt hKle hR
    let u := (ctx.ℓ q) ^ δ
    let P := momentSide (r q) ^ (h : ℝ)
    have hx := (ctx.hℓ_pos q).1
    have hu : 0 < u := Real.rpow_pos_of_pos hx _
    have hP : 0 < P := Real.rpow_pos_of_pos (momentSide_pos _) _
    let I := Fin n × Fin (ctx.jMax q + 1)
    let f : I → Mat k m × E m → ℝ := fun a p ↦
      if r q ≤ a.2.val then
        momentEnergy ctx q b (r q) a.2.val (wt q a.1) p
      else 0
    have hf : ∀ a, Measurable (f a) := by
      intro a
      by_cases ha : r q ≤ a.2.val
      · simpa only [f, if_pos ha] using
          moment_energy_measurable ctx q b (r q) a.2.val (wt q a.1) (hwt q a.1)
      · simp only [f, if_neg ha]
        exact measurable_const
    have hfbound : ∀ a, ∫⁻ p in T q, ENNReal.ofReal (f a p) ∂(ctx.Λ q) ≤
        ENNReal.ofReal (G q * (P * u ^ 3)) := by
      intro a
      by_cases ha : r q ≤ a.2.val
      · simp only [f, if_pos ha]
        exact hsq a.2.val ha (Nat.le_of_lt_succ a.2.isLt) (wt q a.1) (hwt q a.1)
      · simp [f, ha]
    have hlarge : (Fintype.card I : ℝ) * G q * u < (ctx.Λ q (T q)).toReal := by
      simpa only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, u] using hGlt
    obtain ⟨p, hp, hpf⟩ := moment_good_point (ctx.Λ q) (T q) (hT q)
      f hf hP hu (hG0 q) hfbound hlarge
    obtain ⟨w, hw, hw1, hw2, hlow⟩ := hmoment p hp
    have hpow := moment_coarse_power (h := h) hx (ctx.hℓ_pos q).2 hR hd hδd
    have hco' : ∀ ω : Fin n, ∀ j : ℕ, j < r q →
        ∀ Q ∈ momentCubes ctx (r q),
        |momentBand ctx q b (r q) j (wt q ω) Q p| ≤ P * u := by
      intro ω j hj Q hQ
      calc
        |momentBand ctx q b (r q) j (wt q ω) Q p|
            ≤ K q * momentSide (r q) ^ (ctx.D - (m : ℝ) - (b.length : ℝ)) :=
              hco (r q) (hrmax q) j hj (wt q ω) (hwt q ω) Q hQ p (hchart q hp)
        _ ≤ K q * (P * u ^ 2) := mul_le_mul_of_nonneg_left hpow (hK0 q)
        _ = (K q * u) * (P * u) := by ring
        _ ≤ 1 * (P * u) :=
          mul_le_mul_of_nonneg_right hKle (mul_nonneg hP.le hu.le)
        _ = P * u := one_mul _
    have hfi' : ∀ ω : Fin n, ∀ j : ℕ, r q ≤ j → j ≤ ctx.jMax q →
        momentEnergy ctx q b (r q) j (wt q ω) p ≤ P * u ^ 2 := by
      intro ω j hj hj'
      let a : I := (ω, ⟨j, Nat.lt_succ_of_le hj'⟩)
      have ha := (hpf a).le
      simpa only [a, f, if_pos hj] using ha
    have hsingle : ∀ ω : Fin n,
        (∑ Q ∈ momentCubes ctx (r q),
          w Q * |ctx.bandJ q b (Set.indicator (horizCube (r q) Q) (wt q ω Q)) p|) ≤
          ((ctx.jMax q + 1 : ℕ) : ℝ) * (C q * u) := by
      intro ω
      exact moment_sum_bands (h := h) ctx q b (r q) (wt q ω) p w
        (hC0 q) hu hw hw1 hw2 (hco' ω) (hfi' ω)
    have hub : lb q ≤ (n : ℝ) * ((ctx.jMax q + 1 : ℕ) : ℝ) * C q * u := by
      calc
        lb q ≤ ∑ ω : Fin n, ∑ Q ∈ momentCubes ctx (r q),
            w Q * |ctx.bandJ q b (Set.indicator (horizCube (r q) Q) (wt q ω Q)) p| :=
              hlow
        _ ≤ ∑ _ω : Fin n, ((ctx.jMax q + 1 : ℕ) : ℝ) * (C q * u) :=
          Finset.sum_le_sum fun ω _ ↦ hsingle ω
        _ = (n : ℝ) * ((ctx.jMax q + 1 : ℕ) : ℝ) * C q * u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    exact (not_lt_of_ge hub) hClt
  exact hevent.exists.elim fun _ h ↦ h

private theorem moment_contradiction {m k i h : ℕ} (ctx : Sec2Data m k)
    (hi1 : 1 ≤ i) (hiα : (i : ℝ) < ctx.α)
    (hprev : ctx.CutoffGain (i - 1))
    (b : OutputMultiIndex m) (hb : b.length = i - 1) (coord : Fin m)
    (φ : ℕ → E k → ℝ) (hφ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
    (hh : h ≤ k) (cols : Fin h ↪ Fin k)
    (rows : ℕ → Fin (h + 1) → E k → ℝ)
    (hrows : ∀ q d, Measurable (rows q d) ∧ ∀ y, |rows q d y| ≤ 1)
    (κ : ℝ) (hκ : 0 < κ)
    (S : ℕ → Set (Mat k m × E m)) (hS : ∀ q, MeasurableSet (S q))
    (lb : ℕ → ℝ)
    (hmass : IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (S q)).toReal))
    (hlb : IsInvSubpower ctx.ℓ lb)
    (hgood : ∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |ctx.bandJ q (coord :: b) (φ q) p| ∧
      lb q ≤ |(minorMatrix ctx q b coord cols (rows q) p).det|)
    (haug : h < k → ∀ᶠ q in atTop, ∀ ψ : E k → ℝ,
      Measurable ψ → (∀ y, |ψ y| ≤ 1) →
      ∀ e : Fin k, (∀ d, cols d ≠ e) →
        ctx.Λ q (S q ∩ {p | (ctx.ℓ q) ^ κ ≤
          |(augMinorMatrix ctx q b coord cols (rows q) ψ e p).det|}) ≤
            ENNReal.ofReal ((ctx.ℓ q) ^ κ)) :
    False := by
  have hdet : ∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |(minorMatrix ctx q b coord cols (rows q) p).det| := by
    filter_upwards [hgood] with q hq
    exact fun p hp ↦ (hq p hp).2
  obtain ⟨c, hc, hca, S', hS', hsub, N, piece, hpiece, M,
    hmass', hN, hM, hM1, hcover, hinv, hrank⟩ :=
      sec2_inverse_and_rank ctx hi1 hiα hprev b hb coord hh cols rows hrows
        S hS lb hmass hlb hdet
  have hbox := moment_box_control ctx coord cols hh c hc hca S' hS'
    N piece hpiece M hN hM hM1 hcover hinv
  have hlen : (coord :: b).length = i := by
    simp only [List.length_cons, hb]
    omega
  have hg : 0 < ctx.α - (i : ℝ) := sub_pos.mpr hiα
  have hd : 0 < ctx.D - (m : ℝ) - (i : ℝ) - (h : ℝ) := by
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    unfold Sec2Data.α at hiα
    linarith
  obtain ⟨ρ, δ, hρ, hρc, hρκ, hρg, hδ, hδg, hδc, hδd⟩ :=
    moment_choose_exponents (k := k) hc hκ hg hd
  have hρa : ρ ≤ ctx.a := by linarith
  obtain ⟨r, hlo, hhi, hrmax, hhi'⟩ := moment_choose_levels ctx hρ hρa
  have hloc := moment_localization ctx b coord φ hφ hh cols rows hrows κ hκ
    S S' hS hS' hsub lb hlb hmass' hgood haug ρ hρ hρκ r hlo hhi
  have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hh
  have hρh : ρ * (h : ℝ) ≤ (k : ℝ) * ρ := by
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_right hhk hρ.le
  have hδc' : ρ * (h : ℝ) + 3 * δ ≤ c * (ctx.α - (i : ℝ)) := by
    nlinarith
  refine moment_endgame ctx (coord :: b) (by simpa only [hlen] using hi1)
    S' lb hlb c ρ δ hδ r hlo hrmax hhi' ?_ ?_ ?_ ?_ ?_ hbox hloc
  · simpa only [hlen] using hg
  · simpa only [hlen] using hδg
  · simpa only [hlen] using hδc'
  · simpa only [hlen] using hd
  · simpa only [hlen] using hδd

/-- Inductive step for `(2.3)` (`eq:cutoffgain`): from `CutoffGain ctx (i - 1)` to
`CutoffGain ctx i` whenever `1 ≤ i < α`. -/
theorem cutoffGain_step {m k i : ℕ} (ctx : Sec2Data m k)
    (hi1 : 1 ≤ i) (hiα : (i : ℝ) < ctx.α) (hprev : ctx.CutoffGain (i - 1)) :
    ctx.CutoffGain i := by
  by_contra hfail
  obtain ⟨sub, hsub, b, hb, coord, φ, hφ, h, hh, cols, rows, hrows,
    κ, hκ, S, hS, lb, hmass, hlb, hgood, haug⟩ :=
      sec2_extract_maximal_minor ctx hi1 hiα hfail
  have hprev' := moment_subseq_gain ctx sub hsub hprev
  exact moment_contradiction (ctx.subseq sub hsub) hi1 hiα hprev'
    b hb coord φ hφ hh cols rows hrows κ hκ S hS lb hmass hlb hgood haug

/-- Equation `(2.3)` (`eq:cutoffgain`) holds for every integer order `0 ≤ i < α`. -/
theorem cutoffGain_all {m k : ℕ} (ctx : Sec2Data m k) :
    ∀ i : ℕ, (i : ℝ) < ctx.α → ctx.CutoffGain i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ctx.cutoffGain_zero
  | succ j ih =>
    intro hj
    have hj_prev : (j : ℝ) < ctx.α := lt_trans (by exact_mod_cast Nat.lt_succ_self j) hj
    exact cutoffGain_step ctx (Nat.succ_pos j) hj (ih hj_prev)

end SparseCovers
