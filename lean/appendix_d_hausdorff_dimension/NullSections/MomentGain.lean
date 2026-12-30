-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Jets
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Moment induction on the retained set
Weighted band estimates and the cost contradiction.

The measure is fixed throughout each estimate. It can already be restricted to the
remaining samples. A measurable majorant avoids requiring a measurable choice of
normal or weights. Square energies always come with an integrability hypothesis.
-/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type} {J : Type*} {f g : Ω → ℝ} {A B C R h t α i : ℝ}

/-- An actual square-integrable majorant, also for functions obtained by pointwise choices. -/
def MomentBound (μ : Measure Ω) (f : Ω → ℝ) (B : ℝ) : Prop :=
  ∃ F : Ω → ℝ, MemLp F 2 μ ∧ (∀ᵐ x ∂μ, |f x| ≤ F x) ∧ lpNorm F 2 μ ≤ B

private theorem moment_lpNorm_two (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

theorem MomentBound.memLp (h : MomentBound μ f B) (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ := by
  obtain ⟨F, hF, hle, _⟩ := h
  exact hF.mono' hf (by simpa only [Real.norm_eq_abs] using hle)

/-- For a measurable sum, use `MomentBound.memLp` as well to recover integrability.
The majorant in `MomentBound` remains available even without measurability. -/
theorem MomentBound.integral_sq_le (h : MomentBound μ f B) :
    ∫ x, (f x) ^ 2 ∂μ ≤ B ^ 2 := by
  obtain ⟨F, hF, hle, hb⟩ := h
  rw [moment_lpNorm_two hF.aestronglyMeasurable] at hb
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (f x))
    hF.integrable_sq ?_) (Real.sqrt_le_iff.mp hb).2
  filter_upwards [hle] with x hx
  exact sq_le_sq.mpr (hx.trans (le_abs_self _))

/-- In the measurable case the majorant formulation is exactly the integral estimate
with integrability. This excludes the zero value of a divergent Bochner integral. -/
theorem momentBound_iff (hf : AEStronglyMeasurable f μ) (hB : 0 ≤ B) :
    MomentBound μ f B ↔ Integrable (fun x ↦ (f x)^2) μ ∧ (∫ x, (f x)^2 ∂μ) ≤ B^2 := by
  refine ⟨fun h ↦ ⟨(h.memLp hf).integrable_sq, h.integral_sq_le⟩, ?_⟩
  rintro ⟨hint, hcost⟩
  have hmem := (memLp_two_iff_integrable_sq hf).mpr hint
  refine ⟨fun x ↦ ‖f x‖, hmem.norm, ae_of_all _ fun x ↦ (Real.norm_eq_abs _).symm.le, ?_⟩
  rw [lpNorm_norm hf, moment_lpNorm_two hf, Real.sqrt_le_left hB]
  exact hcost

theorem MomentBound.add (hf : MomentBound μ f A) (hg : MomentBound μ g B) :
    MomentBound μ (fun x ↦ f x + g x) (A + B) := by
  obtain ⟨F, hF, h1, hA⟩ := hf
  obtain ⟨G, hG, h2, hB⟩ := hg
  refine ⟨F + G, hF.add hG, ?_, (lpNorm_add_le hF (by norm_num)).trans (add_le_add hA hB)⟩
  filter_upwards [h1, h2] with x hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- The triangle inequality has no loss in the number of bands or monomials. -/
theorem MomentBound.sum {s : Finset J} {F : J → Ω → ℝ} {b : J → ℝ}
    (hf : ∀ j ∈ s, MomentBound μ (F j) (b j)) :
    MomentBound μ (fun x ↦ ∑ j ∈ s, F j x) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, MemLp.zero, ae_of_all _ fun x ↦ by simp, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

theorem MomentBound.weaken (hf : MomentBound μ f A) (hab : A ≤ B) :
    MomentBound μ f B := by
  obtain ⟨F, hF, hle, hb⟩ := hf
  exact ⟨F, hF, hle, hb.trans hab⟩

/-- A uniform pointwise lower bound on the remaining set costs its square root mass. -/
theorem MomentBound.lower (hf : MomentBound μ f B) {b : ℝ}
    (hb : ∀ᵐ x ∂μ, b ≤ f x) :
    b * Real.sqrt (μ.real univ) ≤ B := by
  obtain ⟨F, hF, hle, hc⟩ := hf
  rcases le_total b 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans
      (lpNorm_nonneg.trans hc)
  have hcomp : ∀ᵐ x ∂μ, ‖b‖ ≤ F x := by
    filter_upwards [hb, hle] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact hx.trans ((le_abs_self _).trans hy)
  have hlp : lpNorm (fun _ : Ω ↦ b) 2 μ ≤ lpNorm F 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_mono_ae_real aestronglyMeasurable_const hcomp)
  rw [lpNorm_const' (by norm_num) (by norm_num), Real.norm_eq_abs, abs_of_nonneg h,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hlp
  exact hlp.trans hc

/-- Cauchy–Schwarz in the cubes, then integration against the same measure.
`A` is the pointwise weight budget, while the energy is bounded only in the integral. -/
theorem moment_band {S : Finset ι} {w G : Ω → ι → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ A)
    (hint : Integrable (fun x ↦ ∑ q ∈ S, (G x q) ^ 2) μ)
    (hcost : A * (∫ x, ∑ q ∈ S, (G x q) ^ 2 ∂μ) ≤ B ^ 2) :
    MomentBound μ (fun x ↦ ∑ q ∈ S, w x q * |G x q|) B := by
  let E := fun x ↦ A * ∑ q ∈ S, (G x q) ^ 2
  have hE : Integrable E μ := hint.const_mul A
  have hpos (x : Ω) : 0 ≤ E x := mul_nonneg hA (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (E x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable
  refine ⟨fun x ↦ Real.sqrt (E x), (memLp_two_iff_integrable_sq hmeas).mpr ?_, ?_, ?_⟩
  · simpa only [Real.sq_sqrt (hpos _)] using hE
  · filter_upwards [hw, hcount] with x hx hc
    exact Real.abs_le_sqrt (weighted_moments S (w x) (G x) hx A _ hc le_rfl)
  · rw [moment_lpNorm_two hmeas, Real.sqrt_le_left hB]
    simp only [Real.sq_sqrt (hpos _)]
    unfold E
    rwa [integral_const_mul]

private theorem moment_sq_pow {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    (t ^ a) ^ 2 = t ^ (2 * a) := by
  rw [mul_comm, Real.rpow_mul ht, Real.rpow_two]

/-- The shear gain cancels the entire cube count, before summing the bands. -/
theorem moment_shear {S : Finset ι} {w G : Ω → ι → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (ht : 0 ≤ t)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hint : Integrable (fun x ↦ ∑ q ∈ S, (G x q) ^ 2) μ)
    (hshear : (∫ x, ∑ q ∈ S, (G x q) ^ 2 ∂μ) ≤ C * R ^ h * t ^ (2 * (α - i))) :
    MomentBound μ (fun x ↦ ∑ q ∈ S, w x q * |G x q|) (C * t ^ (α - i)) := by
  refine moment_band (by positivity) (by positivity) hw hcount hint ?_
  refine (mul_le_mul_of_nonneg_left hshear (by positivity : 0 ≤ C * R ^ (-h))).trans_eq ?_
  rw [mul_pow, moment_sq_pow ht, Real.rpow_neg hR.le]
  have := Real.rpow_pos_of_pos hR h
  field_simp

theorem integral_sq_moment_shear {S : Finset ι} {w G : Ω → ι → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (ht : 0 ≤ t)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hint : Integrable (fun x ↦ ∑ q ∈ S, (G x q) ^ 2) μ)
    (hshear : (∫ x, ∑ q ∈ S, (G x q) ^ 2 ∂μ) ≤ C * R ^ h * t ^ (2 * (α - i))) :
    (∫ x, (∑ q ∈ S, w x q * |G x q|) ^ 2 ∂μ) ≤ C ^ 2 * t ^ (2 * (α - i)) := by
  simpa only [mul_pow, moment_sq_pow ht] using
    (moment_shear hC hR ht hw hcount hint hshear).integral_sq_le

/-- Lower-integral version of the cancellation. This needs no measurability or
integrability assumptions on the choices or the energy. -/
theorem lintegral_sq_moment_shear {S : Finset ι} {w G : Ω → ι → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hshear : (∫⁻ x, ENNReal.ofReal (∑ q ∈ S, (G x q) ^ 2) ∂μ) ≤
      ENNReal.ofReal (C * R ^ h * t ^ (2 * (α - i)))) :
    (∫⁻ x, ENNReal.ofReal ((∑ q ∈ S, w x q * |G x q|) ^ 2) ∂μ) ≤
      ENNReal.ofReal (C ^ 2 * t ^ (2 * (α - i))) := by
  have hA : 0 ≤ C * R ^ (-h) := by positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (C * R ^ (-h)) *
        ENNReal.ofReal (∑ q ∈ S, (G x q) ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hw, hcount] with x hx hc
      rw [← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (weighted_moments S (w x) (G x) hx _ _ hc le_rfl)
    _ ≤ ENNReal.ofReal (C * R ^ (-h)) * ENNReal.ofReal (C * R ^ h * t ^ (2 * (α - i))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left hshear zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA, Real.rpow_neg hR.le]
      have := Real.rpow_pos_of_pos hR h
      congr 1
      field_simp

/-- On the finer bands there is no shear gain. The remaining loss is `R^(-h/2)`. -/
theorem moment_fine {S : Finset ι} {w G : Ω → ι → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (ht : 0 ≤ t)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hint : Integrable (fun x ↦ ∑ q ∈ S, (G x q) ^ 2) μ)
    (henergy : (∫ x, ∑ q ∈ S, (G x q) ^ 2 ∂μ) ≤ C * t ^ (2 * (α - i))) :
    MomentBound μ (fun x ↦ ∑ q ∈ S, w x q * |G x q|) (C * R ^ (-h/2) * t ^ (α - i)) := by
  refine moment_band (by positivity) (by positivity) hw hcount hint ?_
  refine (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ C * R ^ (-h))).trans_eq ?_
  rw [mul_pow, mul_pow, moment_sq_pow ht, moment_sq_pow hR.le,
    show 2 * (-h / 2) = -h by ring]
  ring

/-! ### Geometric summation of the bands -/

/-- A common geometric constant for all finite selections of dyadic levels. -/
def momentGeom (a : ℝ) : ℝ := (1 - (2⁻¹ : ℝ) ^ a)⁻¹

theorem momentGeom_pos {a : ℝ} (ha : 0 < a) : 0 < momentGeom a :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))

private theorem moment_side_ratio {n j : ℕ} (h : j ≤ n) :
    side n = side j * (2⁻¹ : ℝ) ^ (n - j) := by
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow, ← pow_add, Nat.add_sub_of_le h]

private theorem moment_geometric_sum {s : Finset ℕ} {T a : ℝ} {t : ℕ → ℝ}
    (d : ℕ → ℕ) (hd : InjOn d s) (ha : 0 < a) (hT : 0 ≤ T)
    (ht : ∀ n ∈ s, 0 ≤ t n ∧ t n ≤ T * (2⁻¹ : ℝ) ^ (d n)) :
    ∑ n ∈ s, t n ^ a ≤ momentGeom a * T ^ a := by
  let r := (2⁻¹ : ℝ) ^ a
  have hr : 0 ≤ r := by unfold r; positivity
  have hsum : HasSum (fun n : ℕ ↦ r ^ n) (momentGeom a) :=
    hasSum_geometric_of_lt_one hr (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  calc
    _ ≤ ∑ n ∈ s, r ^ d n * T ^ a := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨ht0, ht1⟩ := ht n hn
      refine (Real.rpow_le_rpow ht0 ht1 ha.le).trans_eq ?_
      rw [Real.mul_rpow hT (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (d n : ℝ), Real.rpow_mul_natCast (by norm_num), mul_comm]
    _ = (∑ j ∈ s.image d, r ^ j) * T ^ a := by rw [Finset.sum_image hd, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_hasSum _ (fun n _ ↦ pow_nonneg hr n) hsum) (by positivity)

theorem moment_dyadic_sum_le {s : Finset ℕ} {T a : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (hs : ∀ n ∈ s, side n ≤ T) :
    ∑ n ∈ s, side n ^ a ≤ momentGeom a * T ^ a := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact mul_nonneg (momentGeom_pos ha).le (by positivity)
  let j := s.min' hne
  have hj (n) (hn : n ∈ s) : j ≤ n := s.min'_le n hn
  refine moment_geometric_sum (fun n ↦ n - j) ?_ ha hT ?_
  · intro n hn m hm he
    change n - j = m - j at he
    have := hj n hn
    have := hj m hm
    omega
  · intro n hn
    refine ⟨(side_pos n).le, ?_⟩
    rw [moment_side_ratio (hj n hn)]
    exact mul_le_mul_of_nonneg_right (hs _ (s.min'_mem hne)) (by positivity)

theorem moment_coarse_sum_le {s : Finset ℕ} (hi : 0 < i) (hR : 0 < R)
    (hs : ∀ n ∈ s, R ≤ side n) :
    ∑ n ∈ s, side n ^ (-i) ≤ momentGeom i * R ^ (-i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact mul_nonneg (momentGeom_pos hi).le (by positivity)
  let j := s.max' hne
  have hj (n) (hn : n ∈ s) : n ≤ j := s.le_max' n hn
  simp_rw [Real.rpow_neg (side_pos _).le, Real.rpow_neg hR.le,
    ← Real.inv_rpow (side_pos _).le, ← Real.inv_rpow hR.le]
  refine moment_geometric_sum (fun n ↦ j - n) ?_ hi (by positivity) ?_
  · intro n hn m hm he
    change j - n = j - m at he
    have := hj n hn
    have := hj m hm
    omega
  · intro n hn
    have hr : R ≤ side n * (2⁻¹ : ℝ) ^ (j - n) :=
      (hs _ (s.max'_mem hne)).trans_eq (moment_side_ratio (hj n hn))
    have ht := side_pos n
    refine ⟨by positivity, ?_⟩
    rw [← one_div, ← div_eq_inv_mul, div_le_div_iff₀ ht hR, one_mul, mul_comm]
    exact hr

/-- The sum of the sheared bands has cost at most a geometric constant times
`C * R^(α-i)`. The levels need not form a consecutive interval. -/
theorem moment_shear_bands {S : Finset ι} {s : Finset ℕ} {w : Ω → ι → ℝ}
    {G : ℕ → Ω → ι → ℝ} (hC : 0 ≤ C) (hR : 0 < R) (ha : i < α)
    (hs : ∀ n ∈ s, side n ≤ R)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hint : ∀ n ∈ s, Integrable (fun x ↦ ∑ q ∈ S, (G n x q) ^ 2) μ)
    (hshear : ∀ n ∈ s, (∫ x, ∑ q ∈ S, (G n x q) ^ 2 ∂μ) ≤
      C * R ^ h * side n ^ (2 * (α - i))) :
    MomentBound μ (fun x ↦ ∑ n ∈ s, ∑ q ∈ S, w x q * |G n x q|)
      (C * momentGeom (α - i) * R ^ (α - i)) := by
  refine (MomentBound.sum (s := s) (F := fun n x ↦ ∑ q ∈ S, w x q * |G n x q|)
    (b := fun n ↦ C * side n ^ (α - i)) fun n hn ↦
      moment_shear hC hR (side_pos n).le hw hcount (hint n hn) (hshear n hn)).weaken ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (moment_dyadic_sum_le (sub_pos.mpr ha) hR.le hs) hC

/-- Unsheared bands below an arbitrary real cutoff `T`, in particular `ℓ^c'`. -/
theorem moment_fine_bands {S : Finset ι} {s : Finset ℕ} {w : Ω → ι → ℝ}
    {G : ℕ → Ω → ι → ℝ} {T : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (ha : i < α)
    (hT : 0 ≤ T) (hs : ∀ n ∈ s, side n ≤ T)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ C * R ^ (-h))
    (hint : ∀ n ∈ s, Integrable (fun x ↦ ∑ q ∈ S, (G n x q) ^ 2) μ)
    (henergy : ∀ n ∈ s, (∫ x, ∑ q ∈ S, (G n x q) ^ 2 ∂μ) ≤
      C * side n ^ (2 * (α - i))) :
    MomentBound μ (fun x ↦ ∑ n ∈ s, ∑ q ∈ S, w x q * |G n x q|)
      (C * R ^ (-h/2) * momentGeom (α - i) * T ^ (α - i)) := by
  refine (MomentBound.sum (s := s) (F := fun n x ↦ ∑ q ∈ S, w x q * |G n x q|)
    (b := fun n ↦ C * R ^ (-h/2) * side n ^ (α - i)) fun n hn ↦
      moment_fine hC hR (side_pos n).le hw hcount (hint n hn) (henergy n hn)).weaken ?_
  rw [← Finset.mul_sum, mul_assoc (C * R ^ (-h/2))]
  exact mul_le_mul_of_nonneg_left (moment_dyadic_sum_le (sub_pos.mpr ha) hT hs) (by positivity)

/-! ### Coarse bands and backward moments -/

/-- Product-rank estimate for the source mass `X = Q(R)`, including the dimension loss. -/
theorem moment_coarse {m z θ X : ℝ} (hR : 0 < R) (hα : α = (z - θ)/2 - m)
    (hX : X ≤ C * R ^ (z - m - θ + h + 1)) :
    X * R ^ (-m - i - h) ≤ C * R ^ (2*α - i + 1) := by
  refine (mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hR.le (-m-i-h))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hR,
    show z - m - θ + h + 1 + (-m - i - h) = 2*α - i + 1 by linarith]

/-- The pointwise kernel estimate summed over all coarse levels and cubes.
The kernel, weight count and source mass constants are kept separate. -/
theorem moment_coarse_bands {S : Finset ι} {s : Finset ℕ} {w : ι → ℝ} {G : ℕ → ι → ℝ}
    {m z θ X K W : ℝ} (hR : 0 < R) (hi : 0 < i) (hα : α = (z - θ)/2 - m)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hx : 0 ≤ X) (hX : X ≤ C * R ^ (z - m - θ + h + 1))
    (hs : ∀ n ∈ s, R ≤ side n) (hw : ∀ q ∈ S, 0 ≤ w q)
    (hcount : ∑ q ∈ S, w q ≤ W * R ^ (-h))
    (hkernel : ∀ n ∈ s, ∀ q ∈ S, |G n q| ≤ K * X * R ^ (-m) * side n ^ (-i)) :
    (∑ n ∈ s, ∑ q ∈ S, w q * |G n q|) ≤
      W * K * momentGeom i * (C * R ^ (2*α - i + 1)) := by
  have hg := momentGeom_pos hi
  calc
    _ ≤ ∑ n ∈ s, W * R ^ (-h) * (K * X * R ^ (-m) * side n ^ (-i)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have ht := side_pos n
      refine (Finset.sum_le_sum (s := S) fun q hq ↦
        mul_le_mul_of_nonneg_left (hkernel n hn q hq) (hw q hq)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ W * R ^ (-h) * (K * X * R ^ (-m) * (momentGeom i * R ^ (-i))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (moment_coarse_sum_le hi hR hs) (by positivity)) (by positivity)
    _ = W * K * momentGeom i * (X * R ^ (-m-i-h)) := by
      rw [show -m-i-h = -m + -i + -h by ring, Real.rpow_add hR, Real.rpow_add hR]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (moment_coarse hR hα hX) (by positivity)

/-- In particular the weight is one when the center lies on the plane. -/
def momentWeight (D : ℕ) (R d : ℝ) : ℝ := if d ≤ R then 1 else (R/d)^D

theorem momentWeight_mem (D : ℕ) (hR : 0 < R) (d : ℝ) :
    0 ≤ momentWeight D R d ∧ momentWeight D R d ≤ 1 := by
  unfold momentWeight
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · rename_i h
    have hd := lt_of_not_ge h
    have hd0 := hR.trans hd
    exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one₀ hd0).mpr hd.le)⟩

/-- The near cubes require only the order-zero bound. On far cubes use the terminal
moment and the recurrence. Here `U q` can be a sum over the finitely many monomials. -/
theorem moment_backward_sum {S : Finset ι} {D : ℕ} {d U : ι → ℝ} {a : ι → ℕ → ℝ}
    {e K k : ℝ} (hR : 0 < R) (he : 0 ≤ e) (hcard : (S.card : ℝ) ≤ K * R ^ (-k))
    (hnear : ∀ q ∈ S, d q ≤ R → |a q 0| ≤ U q)
    (hfar : ∀ q ∈ S, R < d q → |a q D| ≤ U q)
    (hrec : ∀ q ∈ S, R < d q → ∀ l < D, |R * a q (l+1) + d q * a q l| ≤ e) :
    |∑ q ∈ S, a q 0| ≤ (∑ q ∈ S, momentWeight D R (d q) * U q) +
      K * D * e * R ^ (-k - 1) := by
  calc
    _ ≤ ∑ q ∈ S, |a q 0| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun q ↦ a q 0)
    _ ≤ ∑ q ∈ S, (momentWeight D R (d q) * U q + D * e / R) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases le_or_gt (d q) R with hd | hd
      · rw [momentWeight, ite_eq_left hd, one_mul]
        exact (hnear q hq hd).trans (le_add_of_nonneg_right (by positivity))
      · rw [momentWeight, ite_eq_right hd.not_ge]
        have hd0 := hR.trans hd
        exact (backward_moments (a q) hR hd he (hrec q hq hd)).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hfar q hq hd) (by positivity)) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (D:ℝ) * e / R by positivity)).trans_eq ?_)
      rw [Real.rpow_sub hR, Real.rpow_one]
      ring

private theorem moment_shell (D : ℕ) (hR : 0 < R) (d : ℝ) :
    ∃ n : ℕ, d ≤ 2^(n+1) * R ∧ momentWeight D R d ≤ ((2:ℝ)^n)⁻¹ ^ D := by
  rcases le_or_gt d R with hd | hd
  · refine ⟨0, ?_, ?_⟩
    · norm_num
      linarith
    · simp [momentWeight, hd]
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hR).mpr hd.le)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨n, ((div_lt_iff₀ hR).mp hhi).le, ?_⟩
  rw [momentWeight, ite_eq_right hd.not_ge]
  have hd0 := hR.trans hd
  refine pow_le_pow_left₀ (by positivity) ?_ D
  rw [div_le_iff₀ hd0, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact (le_div_iff₀ hR).mp hlo

/-- A shell count at radius `2^(n+1) R` implies the required weight budget.
The fixed factor for the extra doubling is included in `W`. No disjointness or
measurability of the shell assignments is needed beyond this pointwise count. -/
theorem moment_weight_count {S : Finset ι} {D : ℕ} {k W : ℝ} {d : ι → ℝ}
    (hR : 0 < R) (hW : 0 ≤ W) (hD : k < D)
    (hcount : ∀ n : ℕ, ((S.filter fun q ↦ d q ≤ 2^(n+1) * R).card : ℝ) ≤
      W * R ^ (-h) * ((2:ℝ)^n) ^ k) :
    ∑ q ∈ S, momentWeight D R (d q) ≤ W * R ^ (-h) * momentGeom (D - k) := by
  choose j hj hw using fun q ↦ moment_shell D hR (d q)
  have hsum := moment_dyadic_sum_le (s := S.image j) (sub_pos.mpr hD)
    zero_le_one (fun n _ ↦ side_le_one n)
  rw [Real.one_rpow, mul_one] at hsum
  rw [← Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem j hq)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ W * R ^ (-h) by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hsub : (S.filter fun q ↦ j q = n) ⊆ (S.filter fun q ↦ d q ≤ 2^(n+1) * R) := by
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq, he ▸ hj q⟩
  have hc := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount n)
  calc
    _ ≤ ∑ _q ∈ S.filter (fun q ↦ j q = n), ((2:ℝ)^n)⁻¹ ^ D := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [← (Finset.mem_filter.mp hq).2]
      exact hw q
    _ ≤ W * R ^ (-h) * ((2:ℝ)^n) ^ k * (((2:ℝ)^n)⁻¹ ^ D) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_assoc, side, zpow_neg, zpow_natCast, Real.inv_rpow (by positivity),
        Real.rpow_sub (by positivity), Real.rpow_natCast, inv_pow, inv_div, div_eq_mul_inv]

/-! ### Choice of scale and the contradiction -/

variable {k c κ ρ δ : ℝ}

/-- Here `c` denotes the paper's `c'`. The five margins allow a loss of `ℓ^(-δ)`
and leave room for both lower bounds. The fine estimate uses the worst case `h = k`. -/
structure MomentPowers (k c κ α i ρ δ : ℝ) : Prop where
  rho_pos : 0 < ρ
  rho_lt : ρ < c
  minor : (k + 1) * ρ < κ/2
  count : k * ρ < c * (α - i)
  delta_pos : 0 < δ
  shear : 4*δ < ρ * (α - i)
  fine : 4*δ < c * (α - i) - ρ*k/2
  coarse : 4*δ < ρ * (2*α - i + 1)
  recurrence : 4*δ < κ - ρ*(k+1)
  exceptional : 4*δ < κ - ρ*k

/-- The choice works simultaneously for every retained rank between zero and `k`. -/
theorem exists_moment_powers (hk : 0 ≤ k) (hc : 0 < c) (hκ : 0 < κ)
    (hi : 0 ≤ i) (ha : i < α) : ∃ ρ δ : ℝ, MomentPowers k c κ α i ρ δ := by
  have hk1 : 0 < k + 1 := by positivity
  have hgap := sub_pos.mpr ha
  obtain ⟨ρ, hr, hb⟩ := exists_between
    (lt_min hc (lt_min (div_pos (half_pos hκ) hk1) (div_pos (mul_pos hc hgap) hk1)))
  obtain ⟨hrc, hb⟩ := lt_min_iff.mp hb
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hb
  have hminor := (lt_div_iff₀' hk1).mp h1
  have hcount : k * ρ < c * (α - i) := by linarith [(lt_div_iff₀' hk1).mp h2]
  let δ := min (ρ * (α - i)) κ / 12
  have hd : 0 < δ := div_pos (lt_min (mul_pos hr hgap) hκ) (by norm_num)
  have hd1 : 12*δ ≤ ρ * (α - i) := by
    unfold δ
    linarith [min_le_left (ρ * (α - i)) κ]
  have hd2 : 12*δ ≤ κ := by
    unfold δ
    linarith [min_le_right (ρ * (α - i)) κ]
  refine ⟨ρ, δ, hr, hrc, hminor, hcount, hd, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [mul_lt_mul_of_pos_right hrc hgap]
  · linarith [mul_pos hr (show 0 < α + 1 by linarith)]
  · linarith
  · linarith

/-- Round `ℓ^ρ` upwards to a dyadic radius. -/
theorem moment_dyadic_radius {ℓ : ℝ} (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) (hr : 0 < ρ) :
    ∃ j : ℕ, ℓ ^ ρ ≤ side j ∧ side j ≤ 2 * ℓ ^ ρ := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one (Real.rpow_pos_of_pos hℓ ρ)
    (Real.rpow_le_one hℓ.le h1 hr.le) (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  refine ⟨j, ?_⟩
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
  rw [pow_succ] at hj
  exact ⟨hj', by linarith⟩

/-- A finite-scale obstruction. The amplitude and square root of the retained mass
are both at least `b`. The two integral estimates and two pointwise estimates are
used separately, with no upper bound on the total mass. -/
theorem moment_gain_contradiction {b : ℝ} {T M F U E : Ω → ℝ}
    (hb : 0 < b) (hsmall : 4*b < 1) (hmass : b^2 ≤ μ.real univ)
    (hlower : ∀ᵐ x ∂μ, b ≤ |T x|)
    (hsplit : ∀ᵐ x ∂μ, |T x| ≤ M x + F x + U x + E x)
    (hmedium : MomentBound μ M (b^3)) (hfine : MomentBound μ F (b^3))
    (hcoarse : ∀ᵐ x ∂μ, U x ≤ b^3) (herror : ∀ᵐ x ∂μ, E x ≤ b^3) : False := by
  have h1 : 2*b^3 < b^2/2 := by nlinarith [mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hb)]
  have h2 : 2*b^3 ≤ b/2 := by nlinarith [mul_lt_mul_of_pos_left hsmall hb]
  have hlow : ∀ᵐ x ∂μ, b/2 ≤ M x + F x := by
    filter_upwards [hlower, hsplit, hcoarse, herror] with x ht hs hu he
    linarith
  have hcost := (hmedium.add hfine).lower hlow
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hmass) (half_pos hb).le
  linarith

/-- Removing a small exceptional set still leaves the mass needed for the
finite-scale contradiction. No measurability of the removed set is required. -/
theorem moment_remaining_mass [IsFiniteMeasure μ] {S E : Set Ω} {b : ℝ}
    (hb : 0 < b) (hsmall : 4*b < 1) (hmass : b ≤ μ.real S) (he : μ.real E ≤ b^3) :
    b^2 ≤ (μ.restrict (S \ E)).real univ := by
  rw [measureReal_restrict_apply_univ]
  have hle : μ.real S ≤ μ.real (S \ E) + μ.real E :=
    (measureReal_mono (show S ⊆ (S \ E) ∪ E by grind)).trans (measureReal_union_le _ _)
  have h1 := mul_lt_mul_of_pos_left hsmall hb
  have h2 := mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos hb)
  nlinarith

private theorem moment_positive_cost {a : ℝ} (ha : 0 ≤ a) (hgap : 4*δ < ρ*a) :
    ∀ᶠ n in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ 2 * side n ^ ρ →
      side n ^ (-δ) * R ^ a ≤ (side n ^ δ)^3 := by
  filter_upwards [absorb_constant (C := (2:ℝ)^a) (show 3*δ < -δ + ρ*a by linarith)]
    with n hn R hR hr
  have ht := side_pos n
  calc
    _ ≤ side n ^ (-δ) * (2 * side n ^ ρ) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR hr ha) (by positivity)
    _ = (2:ℝ)^a * side n ^ (-δ + ρ*a) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_add ht, Real.rpow_mul ht.le]
      ring
    _ ≤ _ := hn.trans_eq (by rw [mul_comm (3:ℝ), Real.rpow_mul ht.le, Real.rpow_ofNat])

private theorem moment_nonpositive_cost {ℓ p q : ℝ} (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1)
    (hR : ℓ ^ ρ ≤ R) (hp : p ≤ 0) (hgap : 4*δ ≤ q + ρ*p) :
    ℓ ^ (-δ) * ℓ ^ q * R ^ p ≤ (ℓ ^ δ)^3 := by
  calc
    _ ≤ ℓ ^ (-δ) * ℓ ^ q * (ℓ ^ ρ) ^ p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hR hp) (by positivity)
    _ = ℓ ^ (-δ + q + ρ*p) := by
      rw [← Real.rpow_mul hℓ.le, ← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
    _ ≤ ℓ ^ (3*δ) := Real.rpow_le_rpow_of_exponent_ge hℓ h1 (by linarith)
    _ = _ := by rw [mul_comm (3:ℝ), Real.rpow_mul hℓ.le, Real.rpow_ofNat]

/-- Uniform estimates for the medium, fine, coarse, recurrence and exceptional costs.
Each coefficient may grow as fast as `ℓ^(-δ)`. The bounds hold throughout the
factor-of-two interval used in rounding the horizontal side. -/
theorem MomentPowers.eventually_small (hp : MomentPowers k c κ α i ρ δ)
    (hi : 0 ≤ i) (ha : i < α) :
    ∀ᶠ n in atTop, 4 * side n ^ δ < 1 ∧
      ∀ R h : ℝ, 0 ≤ h → h ≤ k → side n ^ ρ ≤ R → R ≤ 2 * side n ^ ρ →
        side n ^ (-δ) * R ^ (α-i) ≤ (side n ^ δ)^3 ∧
        side n ^ (-δ) * R ^ (-h/2) * (side n ^ c) ^ (α-i) ≤ (side n ^ δ)^3 ∧
        side n ^ (-δ) * R ^ (2*α-i+1) ≤ (side n ^ δ)^3 ∧
        side n ^ (-δ) * side n ^ κ * R ^ (-k-1) ≤ (side n ^ δ)^3 ∧
        side n ^ (-δ) * side n ^ κ * R ^ (-k) ≤ (side n ^ δ)^3 := by
  have hlim := (side_power_small hp.delta_pos).const_mul 4
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
    moment_positive_cost (sub_nonneg.mpr ha.le) hp.shear,
    moment_positive_cost (by linarith : 0 ≤ 2*α-i+1) hp.coarse] with n hn hs hc
  refine ⟨hn, ?_⟩
  intro R h hh hk hR hr
  have ht := side_pos n
  have hR0 := (Real.rpow_nonneg ht.le ρ).trans hR
  refine ⟨hs R hR0 hr, ?_, hc R hR0 hr, ?_, ?_⟩
  · rw [mul_right_comm, ← Real.rpow_mul ht.le]
    exact moment_nonpositive_cost ht (side_le_one n) hR (by linarith)
      (by linarith [hp.fine, mul_le_mul_of_nonneg_left hk hp.rho_pos.le])
  · exact moment_nonpositive_cost ht (side_le_one n) hR (by linarith)
      (by linarith [hp.recurrence])
  · exact moment_nonpositive_cost ht (side_le_one n) hR (by linarith)
      (by linarith [hp.exceptional])

/-- The last step of the induction on the retained samples. The data, the radius
and even the finite measure may vary with the depth. `S` carries the large derivative
and `D` is the union of the discarded sets for the larger minors. -/
theorem MomentPowers.eventually_contradiction (hp : MomentPowers k c κ α i ρ δ)
    (hi : 0 ≤ i) (ha : i < α) :
    ∀ᶠ n in atTop, ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (S D : Set Ω)
      (T M F U E : Ω → ℝ) (R h : ℝ), 0 ≤ h → h ≤ k →
      side n ^ ρ ≤ R → R ≤ 2 * side n ^ ρ →
      side n ^ δ ≤ ν.real S →
      ν.real D ≤ side n ^ (-δ) * side n ^ κ * R ^ (-k) →
      (∀ᵐ x ∂ν.restrict S, side n ^ δ ≤ |T x|) →
      (∀ᵐ x ∂ν.restrict (S \ D), |T x| ≤ M x + F x + U x + E x) →
      MomentBound (ν.restrict (S \ D)) M (side n ^ (-δ) * R ^ (α-i)) →
      MomentBound (ν.restrict (S \ D)) F
        (side n ^ (-δ) * R ^ (-h/2) * (side n ^ c) ^ (α-i)) →
      (∀ᵐ x ∂ν.restrict (S \ D), U x ≤ side n ^ (-δ) * R ^ (2*α-i+1)) →
      (∀ᵐ x ∂ν.restrict (S \ D), E x ≤ side n ^ (-δ) * side n ^ κ * R ^ (-k-1)) →
      False := by
  filter_upwards [hp.eventually_small hi ha] with n hn
  intro ν inst S D T M F U E R h hh hk hR hr hm hd ht hsplit hM hF hU hE
  obtain ⟨hs, hf, hc, he, hx⟩ := hn.2 R h hh hk hR hr
  have hb := Real.rpow_pos_of_pos (side_pos n) δ
  exact moment_gain_contradiction hb hn.1 (moment_remaining_mass hb hn.1 hm (hd.trans hx))
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset ht) hsplit
    (hM.weaken hs) (hF.weaken hf) (hU.mono fun _ h ↦ h.trans hc) (hE.mono fun _ h ↦ h.trans he)

end NullSections
