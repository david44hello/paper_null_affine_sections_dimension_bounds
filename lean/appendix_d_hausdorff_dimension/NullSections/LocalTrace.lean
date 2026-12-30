-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.BandTrace
public import NullSections.SobolevBox

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Local Sobolev bounds for the centered trace bands -/

variable {k m : ℕ} {w : Z k m → ℝ} {c : E k} {R : ℝ}

namespace LocalTrace

/-- Matrix entries followed by output coordinates. -/
abbrev Axis (k m : ℕ) := (Fin m × Fin k) ⊕ Fin m

theorem card_axis (k m : ℕ) : Fintype.card (Axis k m) = m * k + m := by
  simp [Axis]

def row : Axis k m → Fin m := Sum.elim Prod.fst id

/-- The half-widths of the physical box. -/
def radius (R : ℝ) (n : ℕ) : Axis k m → ℝ :=
  Sum.elim (fun _ ↦ side n / R) (fun _ ↦ side n)

theorem radius_pos (hR : 0 < R) (n : ℕ) (i : Axis k m) : 0 < radius R n i := by
  cases i <;> simp only [radius, Sum.elim_inl, Sum.elim_inr, side] <;> positivity

/-- One step in unit-cube parameters. -/
def dir (R : ℝ) (n : ℕ) : Axis k m → Tests k m
  | .inl (i, l) => (Matrix.single i l (side n / R), 0)
  | .inr i => (0, EuclideanSpace.single i (side n))

def factor (c : E k) (R : ℝ) : Axis k m → Z k m → ℝ
  | .inl (_, l), y => (y.1 l - c l) / R
  | .inr _, _ => 1

/-- No repeated differentiation in any one axis. Distinct axes may have the same row. -/
def weight (w : Z k m → ℝ) (c : E k) (R : ℝ) (S : Finset (Axis k m)) (y : Z k m) : ℝ :=
  (∏ i ∈ S, factor c R i y) * w y

def orders (L : List (Fin m)) (S : Finset (Axis k m)) : List (Fin m) :=
  S.toList.map row ++ L

@[simp] theorem orders_length (L : List (Fin m)) (S : Finset (Axis k m)) :
    (orders L S).length = S.card + L.length := by simp [orders]

theorem orders_insert (L : List (Fin m)) {S : Finset (Axis k m)} {i : Axis k m}
    (hi : i ∉ S) :
    (orders L (insert i S)).Perm (row i :: orders L S) :=
  ((Finset.toList_insert hi).map row).append_right L

@[simp] theorem weight_empty (w : Z k m → ℝ) (c : E k) (R : ℝ) : weight w c R ∅ = w := by
  funext y
  simp [weight]

theorem weight_insert (w : Z k m → ℝ) (c : E k) (R : ℝ) {S : Finset (Axis k m)}
    {i : Axis k m} (hi : i ∉ S) :
    weight w c R (insert i S) = fun y ↦ factor c R i y * weight w c R S y := by
  funext y
  rw [weight, Finset.prod_insert hi, mul_assoc]
  rfl

theorem measurable_weight (hw : Measurable w) (c : E k) (R : ℝ) (S : Finset (Axis k m)) :
    Measurable (weight w c R S) := by
  have h (i : Axis k m) : Continuous (factor c R i) := by
    rcases i with ⟨i, l⟩ | i
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_fst).sub
        continuous_const).div_const _
    · exact continuous_const
  exact (continuous_finsetProd S (fun i _ ↦ h i)).measurable.mul hw

theorem support_weight_subset (w : Z k m → ℝ) (c : E k) (R : ℝ) (S : Finset (Axis k m)) :
    Function.support (weight w c R S) ⊆ Function.support w := by
  intro y hy h
  exact hy (by simp [weight, h])

theorem abs_factor_le_one (hR : 0 < R) {y : Z k m} (hy : ‖y.1 - c‖ ≤ R)
    (i : Axis k m) : |factor c R i y| ≤ 1 := by
  rcases i with ⟨i, l⟩ | i
  · rw [factor, abs_div, abs_of_pos hR, div_le_one hR]
    exact (PiLp.norm_apply_le (y.1 - c) l).trans hy
  · simp [factor]

/-- The localized weights have the very same pointwise majorant as the original one. -/
theorem abs_weight_le (hR : 0 < R) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (S : Finset (Axis k m)) (y : Z k m) : |weight w c R S y| ≤ |w y| := by
  by_cases hy : w y = 0
  · simp [weight, hy]
  rw [weight, abs_mul, Finset.abs_prod]
  exact mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀
    (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ abs_factor_le_one hR (hs y hy) i))

theorem integrable_weight {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (S : Finset (Axis k m)) : Integrable (weight w c R S) μ :=
  Integrable.of_bound (measurable_weight hw c R S).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ (abs_weight_le hR hs S y).trans (hb y))

end LocalTrace

open LocalTrace

/-- Commutativity of the frequency factors makes the derivative order immaterial. -/
theorem Chart.traceBand_perm (Q : Chart k m) (w : Z k m → ℝ) {L L' : List (Fin m)}
    (h : L.Perm L') (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) :
    Q.traceBand w L u n A v = Q.traceBand w L' u n A v := by
  have he (ξ : E m) : traceBandMultiplier L n u ξ = traceBandMultiplier L' n u ξ := by
    unfold traceBandMultiplier
    rw [(h.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod_eq]
  unfold Chart.traceBand
  simp_rw [he]

/-- Shear the output coordinate so the horizontal derivative sees only `y.1 - c`. -/
def Chart.localTraceBand (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) : ℝ :=
  Q.traceBand w L u n p.1 (p.2 - Matrix.toEuclideanLin p.1 c)

/-- Mixed derivatives in parameters normalized by the half-widths. -/
def Chart.localTraceMixed (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (S : Finset (Axis k m)) (p : Tests k m) : ℝ :=
  side n ^ S.card * Q.localTraceBand (weight w c R S) c (orders L S) u n p

@[simp] theorem Chart.localTraceMixed_empty (Q : Chart k m) (w : Z k m → ℝ) (c : E k)
    (R : ℝ) (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Q.localTraceMixed w c R L u n ∅ = Q.localTraceBand w c L u n := by
  funext p
  simp [Chart.localTraceMixed, orders]

private theorem continuous_shear (c : E k) :
    Continuous (fun p : Tests k m ↦ (p.1, p.2 - Matrix.toEuclideanLin p.1 c)) :=
  continuous_fst.prodMk (continuous_PA.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

theorem Chart.continuous_localTraceBand (Q : Chart k m) (hw : Integrable w Q.avg) (c : E k)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) : Continuous (Q.localTraceBand w c L u n) :=
  (Q.continuous_traceBand hw L u n).comp (continuous_shear c)

theorem Chart.measurable_localTraceBand_joint (Q : Chart k m) (hw : Measurable w) (c : E k)
    (L : List (Fin m)) :
    Measurable (fun p : ℕ × ℝ × Tests k m ↦ Q.localTraceBand w c L p.2.1 p.1 p.2.2) :=
  (Q.measurable_traceBand_joint hw L).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((continuous_shear c).measurable.comp measurable_snd.snd)))

theorem Chart.measurable_localTraceMixed_joint (Q : Chart k m) (hw : Measurable w) (c : E k)
    (R : ℝ) (L : List (Fin m)) (S : Finset (Axis k m)) :
    Measurable (fun p : ℕ × ℝ × Tests k m ↦ Q.localTraceMixed w c R L p.2.1 p.1 S p.2.2) :=
  ((measurable_of_countable (fun n ↦ side n ^ S.card)).comp measurable_fst).mul
    (Q.measurable_localTraceBand_joint (measurable_weight hw c R S) c (orders L S))

theorem Chart.continuous_localTraceMixed (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (S : Finset (Axis k m)) :
    Continuous (Q.localTraceMixed w c R L u n S) :=
  continuous_const.mul (Q.continuous_localTraceBand (integrable_weight hR hw hb hs S) c _ u n)

namespace LocalTrace

/-! Work with the combined phase. In particular the dominated differentiation
argument never needs an uncentered first moment of the source. -/

private def phase (c : E k) (p : Tests k m) (ξ : E m) (y : Z k m) : ℝ :=
  inner ℝ (p.2 - PA p.1 (y.1 - c, y.2)) ξ

private theorem phase_eq (c : E k) (p : Tests k m) (ξ : E m) (y : Z k m) :
    phase c p ξ y = inner ℝ (PA p.1 y) (-ξ) +
      inner ℝ (p.2 - Matrix.toEuclideanLin p.1 c) ξ := by
  simp only [phase, PA, map_sub, inner_neg_right, inner_sub_left]
  ring

private theorem single_apply (i : Fin m) (l : Fin k) (a : ℝ) (x : E k) :
    Matrix.toEuclideanLin (Matrix.single i l a) x =
      EuclideanSpace.single i (a * x l) := by
  ext j
  change (∑ b, Matrix.single i l a j b * x b) = _
  by_cases hj : j = i
  · subst j
    simp [Matrix.single, ite_mul, EuclideanSpace.single]
  · simp [Matrix.single, Ne.symm hj, EuclideanSpace.single, hj]

private theorem phase_dir (c : E k) (R : ℝ) (n : ℕ) (p : Tests k m) (ξ : E m)
    (y : Z k m) (i : Axis k m) (r : ℝ) :
    phase c (p + r • dir R n i) ξ y =
      phase c p ξ y + r * (side n * factor c R i y * ξ (row i)) := by
  have hp (q : Tests k m) : p + r • q = (p.1 + r • q.1, p.2 + r • q.2) := rfl
  rw [hp]
  rcases i with ⟨j, l⟩ | j <;>
    simp only [phase, PA,
      dir, row, Sum.elim_inl, Sum.elim_inr, id_eq, factor, smul_zero, add_zero, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, single_apply, inner_sub_left,
      inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
      PiLp.sub_apply] <;> ring

private def source (w : Z k m → ℝ) (c : E k) (p : Tests k m) (ξ : E m) (y : Z k m) : ℂ :=
  (w y : ℂ) * Complex.exp ((phase c p ξ y : ℂ) * Complex.I)

private theorem source_norm (w : Z k m → ℝ) (c : E k) (p : Tests k m) (ξ : E m)
    (y : Z k m) : ‖source w c p ξ y‖ = ‖w y‖ := by
  rw [source, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private theorem source_integrable {μ : Measure (Z k m)} (hw : Integrable w μ)
    (c : E k) (p : Tests k m) (ξ : E m) : Integrable (source w c p ξ) μ := by
  have hA : Continuous (PA p.1) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun y ↦ Complex.exp ((phase c p ξ y : ℂ) * Complex.I)) := by
    simp_rw [phase_eq]
    fun_prop
  exact hw.norm.mono' ((hw.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
    he.aestronglyMeasurable) (ae_of_all _ fun y ↦ (source_norm w c p ξ y).le)

private theorem source_integral (μ : Measure (Z k m)) (w : Z k m → ℝ) (c : E k)
    (p : Tests k m) (ξ : E m) :
    (∫ y, source w c p ξ y ∂μ) = weightedChar μ w p.1 ξ *
      Complex.exp ((inner ℝ (p.2 - Matrix.toEuclideanLin p.1 c) ξ : ℂ) * Complex.I) := by
  rw [weightedChar, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    rw [source, phase_eq, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc]

private theorem source_deriv (w : Z k m → ℝ) (c : E k) (R : ℝ) (n : ℕ) (p : Tests k m)
    (ξ : E m) (i : Axis k m) (y : Z k m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ source w c (p + r • dir R n i) ξ y)
      ((side n : ℂ) * (Complex.I * (ξ (row i) : ℂ)) *
        source (fun z ↦ factor c R i z * w z) c (p + s • dir R n i) ξ y) s := by
  have hx : HasDerivAt (fun r : ℝ ↦ phase c (p + r • dir R n i) ξ y)
      (side n * factor c R i y * ξ (row i)) s := by
    simp_rw [phase_dir]
    simpa only [one_mul] using
      (((hasDerivAt_id' s).mul_const (side n * factor c R i y * ξ (row i))).const_add
        (phase c p ξ y))
  convert (hx.ofReal_comp.mul_const Complex.I).cexp.const_mul (w y : ℂ) using 1
  · rfl
  simp only [source, Complex.ofReal_mul]
  ring

private theorem source_integral_deriv {μ : Measure (Z k m)} (hw : Integrable w μ)
    (n : ℕ) (p : Tests k m) (ξ : E m) (i : Axis k m)
    (hi : Integrable (fun z ↦ factor c R i z * w z) μ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ y, source w c (p + r • dir R n i) ξ y ∂μ)
      ((side n : ℂ) * (Complex.I * (ξ (row i) : ℂ)) *
        ∫ y, source (fun z ↦ factor c R i z * w z) c (p + s • dir R n i) ξ y ∂μ) s := by
  let path := fun r : ℝ ↦ p + r • dir R n i
  let a := fun z ↦ factor c R i z * w z
  let d := (side n : ℂ) * (Complex.I * (ξ (row i) : ℂ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ source w c (path r) ξ) (F' := fun r y ↦ d * source a c (path r) ξ y)
    (bound := fun y ↦ ‖d‖ * ‖a y‖) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun r ↦ (source_integrable hw c (path r) ξ).aestronglyMeasurable)
    (source_integrable hw c (path s) ξ)
    ((source_integrable hi c (path s) ξ).const_mul d).aestronglyMeasurable
    (ae_of_all _ fun y r _ ↦ by rw [norm_mul, source_norm])
    (hi.norm.const_mul ‖d‖) (ae_of_all _ fun y r _ ↦ source_deriv w c R n p ξ i y r)
  rw [integral_const_mul] at h
  exact h.2

variable {Q : Chart k m}

private def frequency (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) (ξ : E m) : ℂ :=
  traceBandMultiplier L n u ξ * ∫ y, source w c p ξ y ∂Q.avg

private theorem frequency_eq (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) (ξ : E m) :
    frequency Q w c L u n p ξ = traceBandMultiplier L n u ξ * weightedChar Q.avg w p.1 ξ *
      Complex.exp ((inner ℝ (p.2 - Matrix.toEuclideanLin p.1 c) ξ : ℂ) * Complex.I) := by
  rw [frequency, source_integral, mul_assoc]

private theorem frequency_integrable (hw : Integrable w Q.avg) (c : E k) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) : Integrable (frequency Q w c L u n p) := by
  have hc : Continuous (frequency Q w c L u n p) := by
    rw [funext (frequency_eq Q w c L u n p)]
    exact ((continuous_traceBandMultiplier L n u).mul
      ((continuous_weightedChar hw).comp (continuous_const.prodMk continuous_id))).mul
        (by fun_prop)
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_traceBandMultiplier L n u).mul_right

private theorem frequency_deriv (hw : Integrable w Q.avg) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) (ξ : E m) (i : Axis k m)
    (hi : Integrable (fun z ↦ factor c R i z * w z) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ frequency Q w c L u n (p + r • dir R n i) ξ)
      ((side n : ℂ) * frequency Q (fun z ↦ factor c R i z * w z) c (row i :: L) u n
        (p + s • dir R n i) ξ) s := by
  convert (source_integral_deriv hw n p ξ i hi s).const_mul
    (traceBandMultiplier L n u ξ) using 1
  · rfl
  simp only [frequency, traceBandMultiplier, List.map_cons, List.prod_cons]
  ring

private theorem frequency_integral_deriv (hw : Integrable w Q.avg) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (p : Tests k m) (i : Axis k m)
    (hi : Integrable (fun z ↦ factor c R i z * w z) Q.avg) :
    HasDerivAt (fun r : ℝ ↦ ∫ ξ, frequency Q w c L u n (p + r • dir R n i) ξ)
      ((side n : ℂ) * ∫ ξ, frequency Q (fun z ↦ factor c R i z * w z) c
        (row i :: L) u n p ξ) 0 := by
  let path := fun r : ℝ ↦ p + r • dir R n i
  let a := fun z ↦ factor c R i z * w z
  let J := row i :: L
  let B := fun ξ : E m ↦ ‖(side n : ℂ)‖ * (‖traceBandMultiplier J n u ξ‖ *
    ∫ y, ‖a y‖ ∂Q.avg)
  have hB : Integrable B :=
    (((continuous_traceBandMultiplier J n u).integrable_of_hasCompactSupport
      (hasCompactSupport_traceBandMultiplier J n u)).norm.mul_const _).const_mul _
  have hbound (ξ : E m) (r : ℝ) :
      ‖(side n : ℂ) * frequency Q a c J u n (path r) ξ‖ ≤ B ξ := by
    rw [norm_mul, frequency_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_weightedChar_le hi _ _) (norm_nonneg _)) (norm_nonneg _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ frequency Q w c L u n (path r))
    (F' := fun r ξ ↦ (side n : ℂ) * frequency Q a c J u n (path r) ξ)
    (bound := B) (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)
    (Eventually.of_forall fun r ↦ (frequency_integrable hw c L u n (path r)).aestronglyMeasurable)
    (frequency_integrable hw c L u n (path 0))
    ((frequency_integrable hi c J u n (path 0)).const_mul (side n : ℂ)).aestronglyMeasurable
    (ae_of_all _ fun ξ r _ ↦ hbound ξ r) hB
    (ae_of_all _ fun ξ r _ ↦ frequency_deriv hw L u n p ξ i hi r)
  rw [integral_const_mul, show path 0 = p by simp [path]] at h
  exact h.2

end LocalTrace

/-- An output direction prepends its index. A matrix direction also inserts the
centered, normalized horizontal coordinate into the source weight. -/
theorem Chart.hasDerivAt_localTraceBand (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) (i : Axis k m)
    (hi : Integrable (fun z ↦ factor c R i z * w z) Q.avg) :
    HasDerivAt (fun r : ℝ ↦ Q.localTraceBand w c L u n (p + r • dir R n i))
      (side n * Q.localTraceBand (fun z ↦ factor c R i z * w z) c (row i :: L) u n p) 0 := by
  have h := frequency_integral_deriv hw L u n p i hi
  simp_rw [frequency_eq] at h
  have h' := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).const_mul
    ((2 * Real.pi) ^ (-(m : ℝ) / 2))
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h'
  unfold localTraceBand traceBand
  rw [mul_left_comm (side n)]
  exact h'

/-- Every subset gives an actual mixed derivative, in any order of insertion. -/
theorem Chart.hasDerivAt_localTraceMixed (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (S : Finset (Axis k m)) (i : Axis k m)
    (hi : i ∉ S) (p : Tests k m) :
    HasDerivAt (fun r : ℝ ↦ Q.localTraceMixed w c R L u n S (p + r • dir R n i))
      (Q.localTraceMixed w c R L u n (insert i S) p) 0 := by
  have hiw := integrable_weight (μ := Q.avg) hR hw hb hs (insert i S)
  rw [weight_insert _ _ _ hi] at hiw
  have h := (Q.hasDerivAt_localTraceBand (integrable_weight hR hw hb hs S)
    (orders L S) u n p i hiw).const_mul (side n ^ S.card)
  unfold localTraceMixed localTraceBand
  rw [Finset.card_insert_of_notMem hi, pow_succ, weight_insert _ _ _ hi,
    Q.traceBand_perm _ (orders_insert L hi), mul_assoc]
  exact h

/-- Pointwise estimate in cube coordinates, valid also at boundary points. -/
theorem Chart.localTraceBand_directional_sq (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m)
    {z : Axis k m → ℝ} (hz : z ∈ Icc (-1) 1) :
    |Q.localTraceBand w c L u n (p + ∑ i, z i • dir R n i)| ^ 2 ≤
      (3 / 2 : ℝ) ^ Fintype.card (Axis k m) *
        ∑ S ∈ (Finset.univ : Finset (Axis k m)).powerset,
          ∫ y in Icc (-1 : Axis k m → ℝ) 1,
            |Q.localTraceMixed w c R L u n S (p + ∑ i, y i • dir R n i)| ^ 2 := by
  simpa only [Chart.localTraceMixed_empty] using
    sobolev_box_directional_sq p (dir R n) (Q.localTraceMixed w c R L u n)
      (Q.continuous_localTraceMixed hR hw hb hs L u n)
      (Q.hasDerivAt_localTraceMixed hR hw hb hs L u n) hz

namespace LocalTrace

/-- Physical coordinates before normalizing the box. -/
def coord : Tests k m →ₗ[ℝ] (Axis k m → ℝ) where
  toFun p := Sum.elim (fun a ↦ p.1 a.1 a.2) (fun j ↦ p.2 j)
  map_add' p q := by funext i; cases i <;> rfl
  map_smul' r p := by funext i; cases i <;> rfl

def point : (Axis k m → ℝ) →ₗ[ℝ] Tests k m where
  toFun x := (Matrix.of (fun i l ↦ x (.inl (i, l))), WithLp.toLp 2 (fun i ↦ x (.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_point (x : Axis k m → ℝ) : coord (point x) = x := by
  funext i
  cases i <;> rfl

@[simp] theorem point_coord (p : Tests k m) : point (coord p) = p := by
  rfl

theorem coord_dir (R : ℝ) (n : ℕ) (i j : Axis k m) :
    coord (dir R n i) j = if j = i then radius R n i else 0 := by
  rcases i with ⟨a, l⟩ | a <;> rcases j with ⟨b, t⟩ | b <;>
    simp [coord, dir, radius, Matrix.single, EuclideanSpace.single, eq_comm]

theorem point_update (hR : 0 < R) (n : ℕ) (x : Axis k m → ℝ) (i : Axis k m) (t : ℝ) :
    point (Function.update x i t) =
      point x + ((t - x i) / radius R n i) • dir R n i := by
  apply (Function.LeftInverse.injective (g := point) (f := coord) point_coord)
  rw [coord_point, map_add, map_smul, coord_point]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord_dir]
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, ite_eq_left rfl, div_mul_cancel₀ _ (radius_pos hR n i).ne']
    ring
  · rw [Function.update_of_ne hj, ite_eq_right hj, mul_zero, add_zero]

/-- The closed physical rectangle, with product Lebesgue measure on the individual
entries and output coordinates. -/
def box (R : ℝ) (n : ℕ) (p : Tests k m) : Set (Axis k m → ℝ) :=
  Icc (coord p - radius R n) (coord p + radius R n)

theorem mem_box_iff (R : ℝ) (n : ℕ) (p q : Tests k m) :
    coord q ∈ box R n p ↔
      (∀ j l, |q.1 j l - p.1 j l| ≤ side n / R) ∧
      (∀ j, |q.2 j - p.2 j| ≤ side n) := by
  have h : coord q ∈ box R n p ↔ ∀ i, |coord q i - coord p i| ≤ radius R n i := by
    simp only [box, mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, abs_le]
    constructor
    · intro ⟨hl, hu⟩ i
      constructor <;> linarith [hl i, hu i]
    · intro ha
      constructor <;> intro i <;> linarith [(ha i).1, (ha i).2]
  rw [h]
  exact ⟨fun ha ↦ ⟨fun j l ↦ ha (.inl (j, l)), fun j ↦ ha (.inr j)⟩, fun ⟨hm, hv⟩ i ↦
    match i with
    | .inl (j, l) => hm j l
    | .inr j => hv j⟩

/-- Undo the normalization to differentiate with respect to a physical entry. -/
private def physical (R : ℝ) (n : ℕ) (F : Finset (Axis k m) → Tests k m → ℝ)
    (S : Finset (Axis k m)) (x : Axis k m → ℝ) : ℝ :=
  (∏ i ∈ S, radius R n i)⁻¹ * F S (point x)

private theorem physical_deriv (hR : 0 < R) (n : ℕ)
    (F : Finset (Axis k m) → Tests k m → ℝ)
    (hd : ∀ S i, i ∉ S → ∀ p : Tests k m,
      HasDerivAt (fun r : ℝ ↦ F S (p + r • dir R n i)) (F (insert i S) p) 0)
    (S : Finset (Axis k m)) (i : Axis k m) (hi : i ∉ S) (x : Axis k m → ℝ) :
    HasDerivAt (fun t ↦ physical R n F S (Function.update x i t))
      (physical R n F (insert i S) x) (x i) := by
  have ht := ((hasDerivAt_id' (x i)).sub_const (x i)).div_const (radius R n i)
  have h := ((hd S i hi (point x)).comp_of_eq (x i) ht (by simp)).const_mul
    (∏ j ∈ S, radius R n j)⁻¹
  simp only [physical, point_update hR n x i, Finset.prod_insert hi, mul_inv]
  convert h using 1
  · rfl
  ring

private theorem physical_integral (hR : 0 < R) (n : ℕ) (p : Tests k m)
    (F : Finset (Axis k m) → Tests k m → ℝ) (S : Finset (Axis k m)) :
    (∏ i ∈ S, (((coord p + radius R n : Axis k m → ℝ) i -
        (coord p - radius R n : Axis k m → ℝ) i) / 2) ^ 2) *
        (∫ x in box R n p, |physical R n F S x| ^ 2) =
      ∫ x in box R n p, |F S (point x)| ^ 2 := by
  have hlen (i : Axis k m) :
      ((coord p + radius R n : Axis k m → ℝ) i -
        (coord p - radius R n : Axis k m → ℝ) i) / 2 = radius R n i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hpos : 0 < ∏ i ∈ S, radius R n i := Finset.prod_pos fun i _ ↦ radius_pos hR n i
  simp only [hlen, physical, sq_abs, mul_pow]
  rw [Finset.prod_pow, integral_const_mul, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]

end LocalTrace

/-- The whole physical rectangle is controlled by the sum of the mean squares of
the normalized mixed derivatives. Lebesgue volume here uses all `m*k + m` entries. -/
theorem Chart.localTraceBand_box_sup_sq (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    (⨆ x : box R n p, |Q.localTraceBand w c L u n (point x)| ^ 2) ≤
      3 ^ Fintype.card (Axis k m) / volume.real (box R n p) *
        ∑ S ∈ (Finset.univ : Finset (Axis k m)).powerset,
          ∫ x in box R n p, |Q.localTraceMixed w c R L u n S (point x)| ^ 2 := by
  let F := Q.localTraceMixed w c R L u n
  have hab (i : Axis k m) : (coord p - radius R n : Axis k m → ℝ) i <
      (coord p + radius R n : Axis k m → ℝ) i :=
    (sub_lt_self _ (radius_pos hR n i)).trans (lt_add_of_pos_right _ (radius_pos hR n i))
  have hc (S) : Continuous (physical R n F S) :=
    continuous_const.mul ((Q.continuous_localTraceMixed hR hw hb hs L u n S).comp
      point.continuous_of_finiteDimensional)
  have hd := physical_deriv hR n F (Q.hasDerivAt_localTraceMixed hR hw hb hs L u n)
  have h := sobolev_box_sup_sq hab (physical R n F) hc (fun S i hi x _ ↦ hd S i hi x)
  have he : physical R n F ∅ = fun x ↦ Q.localTraceBand w c L u n (point x) := by
    funext x
    simp [physical, F]
  rw [he] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl (fun S _ ↦ physical_integral hR n p F S)

namespace LocalTrace

/-! Transfer the bound to the project's matrix volume and Euclidean output volume. -/

theorem measurableEmbedding_coord (k m : ℕ) :
    MeasurableEmbedding (coord : Tests k m → (Axis k m → ℝ)) := by
  have hc : Continuous (coord : Tests k m → (Axis k m → ℝ)) := by
    apply continuous_pi
    rintro (⟨j, l⟩ | j)
    · exact continuous_fst.matrix_elem j l
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  let e : Tests k m ≃ᵐ (Axis k m → ℝ) :=
    { toFun := coord
      invFun := point
      left_inv := point_coord
      right_inv := coord_point
      measurable_toFun := hc.measurable
      measurable_invFun := point.continuous_of_finiteDimensional.measurable }
  exact e.measurableEmbedding

private theorem matrix_rectangle (s : Fin m → Fin k → Set ℝ)
    (hs : ∀ j l, MeasurableSet (s j l)) :
    matrixVolume k m {A | ∀ j l, A j l ∈ s j l} = ∏ j, ∏ l, volume (s j l) := by
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  have hS : MeasurableSet {A : Mat k m | ∀ j l, A j l ∈ s j l} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun l ↦
      (continuous_id.matrix_elem j l).measurable (hs j l)
  have he : Matrix.of ⁻¹' {A : Mat k m | ∀ j l, A j l ∈ s j l} =
      univ.pi (fun j ↦ univ.pi (s j)) := by
    ext A
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi]
    rfl
  rw [matrixVolume, Measure.map_apply hm hS, he, volume_pi_pi]
  simp_rw [volume_pi_pi]

theorem measurePreserving_coord (k m : ℕ) :
    MeasurePreserving coord ((matrixVolume k m).prod (volume : Measure (E m))) volume := by
  have hm := (measurableEmbedding_coord k m).measurable
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : (coord : Tests k m → (Axis k m → ℝ)) ⁻¹' univ.pi s =
      {A : Mat k m | ∀ j l, A j l ∈ s (.inl (j, l))} ×ˢ
      (WithLp.ofLp ⁻¹' univ.pi (fun j ↦ s (.inr j)) : Set (E m)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun j l ↦ h (.inl (j, l)), fun j ↦ h (.inr j)⟩, fun ⟨ha, hv⟩ i ↦
      match i with
      | .inl (j, l) => ha j l
      | .inr j => hv j⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    matrix_rectangle _ (fun j l ↦ hs (.inl (j, l))),
    (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      (MeasurableSet.univ_pi (fun j ↦ hs (.inr j))).nullMeasurableSet,
    volume_pi_pi, Fintype.prod_sum_type, Fintype.prod_prod_type]

/-- A box in centered tests `(A,v)`, before the shear `v ↦ v - A c`. -/
def testBox (R : ℝ) (n : ℕ) (p : Tests k m) : Set (Tests k m) :=
  coord ⁻¹' box R n p

theorem mem_testBox_iff (R : ℝ) (n : ℕ) (p q : Tests k m) :
    q ∈ testBox R n p ↔
      (∀ j l, |q.1 j l - p.1 j l| ≤ side n / R) ∧
      (∀ j, |q.2 j - p.2 j| ≤ side n) :=
  mem_box_iff R n p q

theorem measurableSet_testBox (R : ℝ) (n : ℕ) (p : Tests k m) :
    MeasurableSet (testBox R n p) :=
  (measurableEmbedding_coord k m).measurable measurableSet_Icc

theorem isCompact_testBox (R : ℝ) (n : ℕ) (p : Tests k m) : IsCompact (testBox R n p) := by
  have he : testBox R n p = point '' box R n p := by
    ext q
    constructor
    · exact fun h ↦ ⟨coord q, h, point_coord q⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [testBox, mem_preimage, coord_point]
  rw [he]
  exact (show IsCompact (box R n p) from isCompact_Icc).image
    point.continuous_of_finiteDimensional

theorem volume_testBox_eq (R : ℝ) (n : ℕ) (p : Tests k m) :
    ((matrixVolume k m).prod volume).real (testBox R n p) = volume.real (box R n p) :=
  (measurePreserving_coord k m).measureReal_preimage
    (show MeasurableSet (box R n p) from measurableSet_Icc).nullMeasurableSet

theorem volume_testBox (hR : 0 < R) (n : ℕ) (p : Tests k m) :
    ((matrixVolume k m).prod volume).real (testBox R n p) =
      (2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m := by
  have h (i : Axis k m) : (coord p - radius R n : Axis k m → ℝ) i ≤
      (coord p + radius R n : Axis k m → ℝ) i :=
    (sub_le_self _ (radius_pos hR n i).le).trans (le_add_of_nonneg_right (radius_pos hR n i).le)
  have he (i : Axis k m) : (coord p + radius R n : Axis k m → ℝ) i -
      (coord p - radius R n : Axis k m → ℝ) i = 2 * radius R n i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [volume_testBox_eq, box, measureReal_def, Real.volume_Icc_pi_toReal h]
  simp only [he]
  rw [Fintype.prod_sum_type]
  simp [radius, Fintype.card_prod]

theorem integral_testBox (R : ℝ) (n : ℕ) (p : Tests k m) (f : Tests k m → ℝ) :
    (∫ q in testBox R n p, f q ∂(matrixVolume k m).prod volume) =
      ∫ x in box R n p, f (point x) := by
  simpa only [point_coord, testBox] using
    (measurePreserving_coord k m).setIntegral_preimage_emb (measurableEmbedding_coord k m)
      (fun x ↦ f (point x)) (box R n p)

theorem sup_testBox (R : ℝ) (n : ℕ) (p : Tests k m) (f : Tests k m → ℝ) :
    (⨆ q : testBox R n p, f q) = ⨆ x : box R n p, f (point x) := by
  have he : range (fun q : testBox R n p ↦ f q) =
      range (fun x : box R n p ↦ f (point x)) := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨coord q.val, q.property⟩, congrArg f (point_coord q.val)⟩
    · rintro ⟨x, rfl⟩
      have hx : point x.val ∈ testBox R n p := by
        rw [testBox, mem_preimage, coord_point]
        exact x.property
      exact ⟨⟨point x.val, hx⟩, rfl⟩
  exact congrArg sSup he

end LocalTrace

/-- Supremum form with the matrix/output product measure. The derivatives in the
integrals are ordinary trace bands, with the normalized horizontal moments and
one factor of `side n` per differentiation. -/
theorem Chart.localTraceBand_sup_sq (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    (⨆ q : testBox R n p, |Q.localTraceBand w c L u n q| ^ 2) ≤
      3 ^ Fintype.card (Axis k m) / ((matrixVolume k m).prod volume).real (testBox R n p) *
        ∑ S ∈ (Finset.univ : Finset (Axis k m)).powerset,
          (side n ^ S.card) ^ 2 *
            ∫ q in testBox R n p,
              |Q.localTraceBand (weight w c R S) c (orders L S) u n q| ^ 2
                ∂(matrixVolume k m).prod volume := by
  rw [sup_testBox R n p (fun q ↦ |Q.localTraceBand w c L u n q| ^ 2), volume_testBox_eq]
  refine (Q.localTraceBand_box_sup_sq hR hw hb hs L u n p).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_testBox, ← integral_const_mul]
  simp only [localTraceMixed, sq_abs, mul_pow]

/-- Pointwise form on the physical box, including its boundary. -/
theorem Chart.localTraceBand_sq (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) {p q : Tests k m} (hq : q ∈ testBox R n p) :
    |Q.localTraceBand w c L u n q| ^ 2 ≤
      3 ^ Fintype.card (Axis k m) / ((matrixVolume k m).prod volume).real (testBox R n p) *
        ∑ S ∈ (Finset.univ : Finset (Axis k m)).powerset,
          (side n ^ S.card) ^ 2 *
            ∫ z in testBox R n p,
              |Q.localTraceBand (weight w c R S) c (orders L S) u n z| ^ 2
                ∂(matrixVolume k m).prod volume := by
  have hi : Integrable w Q.avg :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hc := (Q.continuous_localTraceBand hi c L u n).abs.pow 2
  refine le_trans ?_ (Q.localTraceBand_sup_sq hR hw hb hs L u n p)
  refine le_ciSup (f := fun z : testBox R n p ↦ |Q.localTraceBand w c L u n z| ^ 2)
    ?_ ⟨q, hq⟩
  exact ((isCompact_testBox R n p).image hc).bddAbove.mono
    (by rintro _ ⟨z, rfl⟩; exact ⟨z.val, z.property, rfl⟩)

end NullSections
