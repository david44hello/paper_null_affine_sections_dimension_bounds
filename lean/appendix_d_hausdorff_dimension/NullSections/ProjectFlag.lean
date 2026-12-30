-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Fixed
public import NullSections.GaussianDop
public import NullSections.Density
public import NullSections.TaylorBand
public import NullSections.MassDim

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Averaging flag projections in graph coordinates

Padding the source with a zero block converts the two projections into one
graph projection for the matrix with rows A and -C. The parameter change
preserves the product of the two matrix box measures.

* `projectFlag_SE` transfers the annular bound at a single scale.
* `projectFlag_fourier` sums these estimates for sources with power growth.
* `projectFlag_L2` gives the density on the original product space. Its
  representative `projectFlagDensity` is jointly measurable. Differentiating
  volume with respect to the projected measure detects a possible singular
  part before the usual derivative is used to identify the density.
-/

variable {k m q d : ℕ}

/-- A flag in graph coordinates, with no orthogonality requirement on the matrices. -/
def projectFlag (A : Mat k m) (C : Mat k q) (x : Z k m) : E m × E q :=
  (PA A x, Matrix.toEuclideanLin C x.1)

/-- Concatenate the two outputs in their given order. -/
def flagCoords (p : E m × E q) : E (m+q) := glueMK m q p.swap

theorem continuous_flagCoords : Continuous (flagCoords (m := m) (q := q)) :=
  (glueMK m q).continuous.comp continuous_swap

theorem flagCoords_norm_sq (p : E m × E q) :
    ‖flagCoords p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, flagCoords, glueMK]
  simp

theorem continuous_projectFlag (A : Mat k m) (C : Mat k q) :
    Continuous (projectFlag A C) :=
  (continuous_PA.comp (continuous_const.prodMk continuous_id)).prodMk
    ((Matrix.toEuclideanLin C).continuous_of_finiteDimensional.comp continuous_fst)

private theorem volume_append (α : Type) [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (fun p : (Fin m → α) × (Fin q → α) ↦ Fin.append p.1 p.2) := by
  let e := MeasurableEquiv.arrowCongr' (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m+q))
    (MeasurableEquiv.refl α)
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin q ↦ α)).symm
  have he : MeasurePreserving e :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _)
  have hf : MeasurePreserving f := volume_measurePreserving_sumPiEquivProdPi_symm _
  have h : (fun p : (Fin m → α) × (Fin q → α) ↦ Fin.append p.1 p.2) = e ∘ f := by
    funext p i
    change Fin.append p.1 p.2 i = f p (finSumFinEquiv.symm i)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]; rfl
  rw [h]
  exact he.comp hf

theorem volume_flagCoords : MeasurePreserving (flagCoords (m := m) (q := q)) := by
  exact (PiLp.volume_preserving_toLp (Fin (m+q))).comp
    ((volume_append (m := m) (q := q) ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin m)).prod (PiLp.volume_preserving_ofLp (Fin q))))

/-- Stacking the two row blocks absorbs the minus sign in the definition of PA. -/
def flagMatrix (p : Mat k m × Mat k q) : Mat k (m+q) :=
  Matrix.of (Fin.append (fun i ↦ p.1 i) (fun i ↦ -p.2 i))

theorem volume_flagMatrix :
    MeasurePreserving (flagMatrix (k := k) (m := m) (q := q)) := by
  exact (volume_append (m := m) (q := q) (Fin k → ℝ)).comp
    ((MeasurePreserving.id (volume : Measure (Fin m → Fin k → ℝ))).prod
      (Measure.measurePreserving_neg (volume : Measure (Fin q → Fin k → ℝ))))

private theorem law_volume (k m : ℕ) (B : ℝ) :
    matrixLaw k m B = (volume : Measure (Mat k m)).restrict (matBox k m B) := by
  have hv : matrixVolume k m = (volume : Measure (Mat k m)) := by
    ext S hS
    have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
      continuous_id.matrixOf.measurable
    rw [matrixVolume, Measure.map_apply hm hS]
    rfl
  rw [matrixLaw, hv]

/-- The parameter measure in the estimates is precisely restricted Lebesgue volume. -/
theorem flagBox_volume (k m q : ℕ) (B : ℝ) :
    (matrixLaw k m B).prod (matrixLaw k q B) =
      volume.restrict (matBox k m B ×ˢ matBox k q B) := by
  rw [law_volume, law_volume, Measure.prod_restrict]
  rfl

theorem flagMatrix_law (B : ℝ) : MeasurePreserving flagMatrix
    ((matrixLaw k m B).prod (matrixLaw k q B)) (matrixLaw k (m+q) B) := by
  have h := volume_flagMatrix (k := k) (m := m) (q := q)
  have hm : MeasurableSet (matBox k (m+q) B) := by
    simp only [matBox, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_id.matrix_elem i l).abs continuous_const).measurableSet
  have he : flagMatrix ⁻¹' (matBox k (m+q) B) = matBox k m B ×ˢ matBox k q B := by
    ext p
    change (∀ i j, |(Fin.append (fun i ↦ p.1 i) (fun i ↦ -p.2 i)) i j| ≤ B) ↔
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ i j, |p.2 i j| ≤ B)
    constructor
    · intro hp
      exact ⟨fun i j ↦ by simpa using hp (Fin.castAdd q i) j,
        fun i j ↦ by simpa using hp (Fin.natAdd m i) j⟩
    · rintro ⟨h₁,h₂⟩ i
      refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
      · simpa using h₁ a
      · simpa using h₂ a
  refine ⟨h.measurable, ?_⟩
  rw [law_volume, law_volume, law_volume, Measure.prod_restrict, ← he,
    ← Measure.restrict_map h.measurable hm]
  exact congrArg (fun ν : Measure (Mat k (m+q)) ↦ ν.restrict (matBox k (m+q) B)) h.map_eq

def flagLift (q : ℕ) (x : Z k m) : Z k (m+q) := (x.1, flagCoords (x.2, (0 : E q)))

theorem continuous_flagLift (q : ℕ) : Continuous (flagLift (k := k) (m := m) q) :=
  continuous_fst.prodMk (continuous_flagCoords.comp (continuous_snd.prodMk continuous_const))

theorem PA_flagLift (p : Mat k m × Mat k q) :
    PA (flagMatrix p) ∘ flagLift q = flagCoords ∘ projectFlag p.1 p.2 := by
  funext x
  ext i
  change Fin.append (fun i ↦ x.2 i) (fun _ : Fin q ↦ (0 : ℝ)) i -
    (∑ j : Fin k, Fin.append (fun i ↦ p.1 i) (fun i ↦ -p.2 i) i j * x.1 j) =
    Fin.append (fun i ↦ x.2 i - ∑ j : Fin k, p.1 i j * x.1 j)
      (fun i ↦ ∑ j : Fin k, p.2 i j * x.1 j) i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [Finset.sum_neg_distrib]

private theorem coords_sub (u v : E m × E q) :
    flagCoords (u - v) = flagCoords u - flagCoords v :=
  map_sub (glueMK m q) u.swap v.swap

private theorem dist_fst_le_coords (u v : E m × E q) :
    dist u.1 v.1 ≤ dist (flagCoords u) (flagCoords v) := by
  rw [dist_eq_norm, dist_eq_norm, ← coords_sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [flagCoords_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem flagLift_ball (q : ℕ) {μ : Measure (Z k m)} {t : ℝ} {X : ℝ≥0∞}
    (h : ∀ x, μ (Metric.closedBall x t) ≤ X) :
    ∀ w, μ.map (flagLift q) (Metric.closedBall w t) ≤ X := by
  intro w
  rw [Measure.map_apply (continuous_flagLift q).measurable measurableSet_closedBall]
  let u := ((glueMK m q).symm w.2).swap
  have heu : flagCoords u = w.2 := (glueMK m q).apply_symm_apply _
  refine (measure_mono ?_).trans (h (w.1,u.1))
  intro x hx
  change dist (flagLift q x) w ≤ t at hx
  rw [Prod.dist_eq, max_le_iff] at hx
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨hx.1, (dist_fst_le_coords (x.2, (0 : E q)) u).trans ?_⟩
  rw [heu]
  exact hx.2

/-- Projection law in concatenated coordinates. -/
def flagLaw (μ : Measure (Z k m)) (p : Mat k m × Mat k q) : Measure (E (m+q)) :=
  (μ.map (projectFlag p.1 p.2)).map flagCoords

instance (μ : Measure (Z k m)) [IsFiniteMeasure μ] (p : Mat k m × Mat k q) :
    IsFiniteMeasure (flagLaw μ p) := by unfold flagLaw; infer_instance

theorem flagLaw_eq (μ : Measure (Z k m)) (p : Mat k m × Mat k q) :
    flagLaw μ p = (μ.map (flagLift q)).map (PA (flagMatrix p)) := by
  have hp : Measurable (PA (flagMatrix p)) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [flagLaw, Measure.map_map continuous_flagCoords.measurable
    (continuous_projectFlag _ _).measurable, Measure.map_map hp
      (continuous_flagLift _).measurable, PA_flagLift]

theorem measurable_flag_SE (μ : Measure (Z k m)) [IsFiniteMeasure μ] (M : ℕ) (t : ℝ) :
    Measurable (fun p : Mat k m × Mat k q ↦ KPlane.SE M t (flagLaw μ p)) := by
  simp_rw [flagLaw_eq]
  exact (dop_measurable_SE _ _ _).comp volume_flagMatrix.measurable

/-- Uniform annular square estimate at one scale. The zero of the multiplier has
order 4(k+m+q). Neither the constant nor the ball hypothesis involves a support radius. -/
theorem projectFlag_SE (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B : ℝ} (hb : 0 < B) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t X : ℝ),
      0 < t → 0 ≤ X → (∀ x, μ (Metric.closedBall x t) ≤ ENNReal.ofReal X) →
      (∫⁻ p, ENNReal.ofReal (KPlane.SE (k+m+q) t (flagLaw μ p))
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        ENNReal.ofReal (S * t ^ (-((m+q : ℕ) : ℝ)) * X) * μ univ := by
  obtain ⟨C, c, hC, hc, hSE⟩ :=
    KPlane.lintegral_SE_le hk hd (k+m+q) (by omega) B hb
  let D := KPlane.shellConst c (k + (m+q)) *
    (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m+q + 1) + 1 : ℕ) : ℝ) ^ (m+q))
  have hD : 0 ≤ D := mul_nonneg (KPlane.shellConst_nonneg hc _) (by positivity)
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro μ _ t X ht hX hball
  let ν := μ.map (flagLift q)
  have hmass := ENNReal.ofReal_toReal (measure_ne_top μ univ)
  have hν : ν univ ≤ ENNReal.ofReal (μ univ).toReal := by
    rw [hmass, show ν = μ.map (flagLift q) from rfl,
      Measure.map_apply (continuous_flagLift q).measurable MeasurableSet.univ, preimage_univ]
  have hZ : KPlane.gZ c t ν ≤ D * (μ univ).toReal * X :=
    KPlane.gZ_le_of_ball hc ht ENNReal.toReal_nonneg hX ν hν (flagLift_ball q hball)
  simp_rw [flagLaw_eq]
  rw [← lintegral_map (dop_measurable_SE ν (k+m+q) t).ennreal_ofReal
    volume_flagMatrix.measurable, (flagMatrix_law B).map_eq, law_volume]
  refine (hSE ν t ht).trans ?_
  rw [← hmass, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hZ
    (show 0 ≤ C * t ^ (-((m+q : ℕ) : ℝ)) by positivity)).trans_eq (by ring)

/-! ### Summing the annuli, including the low-frequency ball -/

private def spectralTerm (M : ℕ) (t : ℝ) (ν : Measure (E d)) (ξ : E d) : ℝ :=
  ‖charFun ν ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)

private theorem measurable_spectralTerm (M : ℕ) (t : ℝ) (ν : Measure (E d))
    [IsFiniteMeasure ν] : Measurable (spectralTerm M t ν) := by
  unfold spectralTerm
  exact (((measurable_charFun (μ := ν)).norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)

private theorem integrable_spectralTerm (hd : 1 ≤ d) (M : ℕ) {t : ℝ} (ht : 0 < t)
    (ν : Measure (E d)) [IsFiniteMeasure ν] : Integrable (spectralTerm M t ν) := by
  have : NeZero d := ⟨by omega⟩
  let b := (4 : ℝ)⁻¹ ^ M * t ^ 2 / 2
  have hb : 0 < b := by unfold b; positivity
  let f := fun x : ℝ ↦ x ^ (2 * (2*M)) * Real.exp (-b * x ^ 2)
  have hi : Integrable (fun ξ : E d ↦ f ‖ξ‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (E d)) (f := f)).mpr ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
      (s := ((Module.finrank ℝ (E d) - 1 + 2 * (2*M) : ℕ) : ℝ))
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity))
    simpa only [Real.rpow_natCast, pow_add, smul_eq_mul, mul_assoc, f] using h
  refine (hi.const_mul (ν.real univ ^ 2 * (t ^ 2) ^ (2*M))).mono'
    (measurable_spectralTerm _ _ _).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := ν) ξ) 2
  have he : -(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2 = -b * ‖ξ‖ ^ 2 := by unfold b; ring
  unfold spectralTerm f
  rw [Real.norm_of_nonneg (by positivity), he, mul_pow, pow_mul ‖ξ‖, ← mul_assoc, ← mul_assoc]
  gcongr

private theorem exists_frequency_scale {x : ℝ} (hx : 1 ≤ x) :
    ∃ n, 1 ≤ side n * x ∧ side n * x ≤ 2 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ] at hn'
  refine ⟨n, ?_⟩
  rw [side, zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity), one_mul, mul_comm (2 : ℝ)]
  exact ⟨hn, hn'.le⟩

private theorem spectralTerm_lower (M : ℕ) (ν : Measure (E d)) (ξ : E d) (hξ : 1 ≤ ‖ξ‖) :
    ∃ n, side n * ‖ξ‖ ≤ 2 ∧ ‖charFun ν ξ‖ ^ 2 ≤ Real.exp 2 * spectralTerm M (side n) ν ξ := by
  obtain ⟨n, hlo, hhi⟩ := exists_frequency_scale hξ
  have hδ : (4 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let x := side n ^ 2 * ‖ξ‖ ^ 2
  have hx : 1 ≤ x := by unfold x; rw [← mul_pow]; exact one_le_pow₀ hlo
  have hx' : x ≤ 4 := by unfold x; rw [← mul_pow]; nlinarith
  have hp : 1 ≤ x ^ (2*M) := one_le_pow₀ hx
  have he : 1 ≤ Real.exp 2 * Real.exp (-(4 : ℝ)⁻¹ ^ M * x / 2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  refine ⟨n, hhi, ?_⟩
  calc
    _ ≤ ‖charFun ν ξ‖ ^ 2 * (x ^ (2*M) * (Real.exp 2 *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * x / 2))) :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hp he)
    _ = _ := by unfold spectralTerm x; ring

/-- Total squared Fourier mass, allowed to be infinite. -/
def flagFourierSquare (ν : Measure (E d)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2)

def flagUnitVol (d : ℕ) : ℝ≥0∞ := volume (Metric.closedBall (0 : E d) 1)

private theorem flagUnitVol_ne_top (d : ℕ) : flagUnitVol d ≠ ∞ := measure_closedBall_lt_top.ne

/-- One annulus contains each frequency outside the unit ball, with a
uniform positive lower bound for the multiplier throughout that annulus. -/
theorem flagFourierSquare_le (hd : 1 ≤ d) (M : ℕ) (ν : Measure (E d)) [IsFiniteMeasure ν] :
    flagFourierSquare ν ≤ (ν univ) ^ 2 * flagUnitVol d +
      ENNReal.ofReal (Real.exp 2) * ∑' n, ENNReal.ofReal (KPlane.SE M (side n) ν) := by
  let U := Metric.closedBall (0 : E d) 1
  let g := U.indicator (fun _ ↦ (ν univ) ^ 2)
  let F := fun n ξ ↦ ENNReal.ofReal (spectralTerm M (side n) ν ξ)
  have hU : MeasurableSet U := measurableSet_closedBall
  have hg : Measurable g := measurable_const.indicator hU
  have hF (n : ℕ) : Measurable (F n) := (measurable_spectralTerm _ _ _).ennreal_ofReal
  have hE (n : ℕ) : ∫⁻ ξ, F n ξ = ENNReal.ofReal (KPlane.SE M (side n) ν) := by
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_spectralTerm hd M (side_pos n) ν)
      (ae_of_all _ fun ξ ↦ by unfold spectralTerm; positivity)).symm
  calc
    _ ≤ ∫⁻ ξ, g ξ + ENNReal.ofReal (Real.exp 2) * ∑' n, F n ξ := by
      refine lintegral_mono fun ξ ↦ ?_
      by_cases hξ : ξ ∈ U
      · refine le_add_right (le_trans (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)) ?_)
        rw [show g ξ = (ν univ)^2 from indicator_of_mem hξ _,
          ENNReal.ofReal_pow measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal
            (measure_ne_top _ _)]
      · have hx : 1 ≤ ‖ξ‖ := le_of_not_ge (by simpa [U, Metric.mem_closedBall] using hξ)
        obtain ⟨n, _, hn⟩ := spectralTerm_lower M ν ξ hx
        refine le_add_left ((ENNReal.ofReal_le_ofReal hn).trans ?_)
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_right (le_tsum (fun i ↦ F i ξ) n) _
    _ = _ := by
      rw [lintegral_add_left hg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum (fun i ↦ (hF i).aemeasurable), lintegral_indicator hU, setLIntegral_const]
      simp_rw [hE]
      rfl

theorem flagLaw_univ (μ : Measure (Z k m)) (p : Mat k m × Mat k q) :
    flagLaw μ p univ = μ univ := by
  rw [flagLaw, Measure.map_apply continuous_flagCoords.measurable MeasurableSet.univ,
    preimage_univ, Measure.map_apply (continuous_projectFlag _ _).measurable MeasurableSet.univ,
    preimage_univ]

private theorem projectFlag_sum_SE (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B s : ℝ}
    (hb : 0 < B) (hs : ((m+q : ℕ) : ℝ) < s) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (G : ℝ),
      0 ≤ G → AllScaleBallBound μ s G →
      (∫⁻ p, ∑' n, ENNReal.ofReal (KPlane.SE (k+m+q) (side n) (flagLaw μ p))
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤ L * ENNReal.ofReal G * μ univ := by
  obtain ⟨S,hS,hSE⟩ := projectFlag_SE hk hd hb
  let δ := s - ((m+q : ℕ) : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hs
  refine ⟨ENNReal.ofReal (dyadicPowerConst δ) * ENNReal.ofReal S, by finiteness, ?_⟩
  intro μ _ G hG hg
  rw [lintegral_tsum (fun n ↦ (measurable_flag_SE μ _ (side n)).ennreal_ofReal.aemeasurable)]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (side n ^ δ) *
        (ENNReal.ofReal S * ENNReal.ofReal G * μ univ) := by
      refine tsum_le_tsum fun n ↦ ?_
      have ht := side_pos n
      refine (hSE μ (side n) (G * side n ^ s) ht (by positivity)
        (hg _ ht (side_le_one n))).trans_eq ?_
      have h : S * side n ^ (-((m+q : ℕ) : ℝ)) * (G * side n ^ s) =
          side n ^ δ * (S * G) := by
        rw [show δ = -((m+q : ℕ) : ℝ) + s by unfold δ; ring, Real.rpow_add ht]
        ring
      rw [h, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS]
      simp only [mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ Real.rpow_nonneg (side_pos n).le _) (hasSum_side_rpow hδ).summable,
        (hasSum_side_rpow hδ).tsum_eq]
      simp only [mul_assoc]

/-- The integrated Fourier mass has separate low-frequency and growth terms. -/
theorem projectFlag_fourier (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B s : ℝ}
    (hb : 0 < B) (hs : ((m+q : ℕ) : ℝ) < s) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (G : ℝ),
      0 ≤ G → AllScaleBallBound μ s G →
      (∫⁻ p, flagFourierSquare (flagLaw μ p) ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        K * (μ univ)^2 + L * ENNReal.ofReal G * μ univ := by
  obtain ⟨L,hL,hsum⟩ := projectFlag_sum_SE hk hd hb hs
  let π₀ := (matrixLaw k m B).prod (matrixLaw k q B)
  have : IsFiniteMeasure (matrixLaw k m B) := matrixLaw_isFinite _ _ _
  have : IsFiniteMeasure (matrixLaw k q B) := matrixLaw_isFinite _ _ _
  have hπ : π₀ univ ≠ ∞ := measure_ne_top _ _
  refine ⟨flagUnitVol (m+q) * π₀ univ, ENNReal.ofReal (Real.exp 2) * L,
    ENNReal.mul_ne_top (flagUnitVol_ne_top _) hπ, by finiteness, ?_⟩
  intro μ _ G hG hg
  calc
    _ ≤ ∫⁻ p, (μ univ)^2 * flagUnitVol (m+q) + ENNReal.ofReal (Real.exp 2) *
        ∑' n, ENNReal.ofReal (KPlane.SE (k+m+q) (side n) (flagLaw μ p)) ∂π₀ := by
      refine lintegral_mono fun p ↦ ?_
      simpa only [flagLaw_univ] using flagFourierSquare_le hd (k+m+q) (flagLaw μ p)
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add (le_of_eq (by ac_rfl))
        ((mul_le_mul_right (hsum μ G hG hg) _).trans_eq ?_)
      simp only [mul_assoc]

theorem measurable_flagFourierSquare (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun p : Mat k m × Mat k q ↦ flagFourierSquare (flagLaw μ p)) := by
  let ν := μ.map (flagLift q)
  have hφ : Measurable (fun u : Mat k (m+q) × E (m+q) ↦ charFun (ν.map (PA u.1)) u.2) := by
    have hp : Continuous (fun z : (Mat k (m+q) × E (m+q)) × Z k (m+q) ↦ PA z.1.1 z.2) :=
      continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hc : Continuous (fun z : (Mat k (m+q) × E (m+q)) × Z k (m+q) ↦
        Complex.exp (((inner ℝ (PA z.1.1 z.2) z.1.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have he : (fun u : Mat k (m+q) × E (m+q) ↦ charFun (ν.map (PA u.1)) u.2) =
        fun u ↦ ∫ x, Complex.exp (((inner ℝ (PA u.1 x) u.2 : ℝ) : ℂ) * Complex.I) ∂ν := by
      funext u
      have hm : Measurable (PA u.1) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      have h : Continuous (fun x : E (m+q) ↦
          Complex.exp (((inner ℝ x u.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
      rw [charFun_apply, integral_map hm.aemeasurable h.aestronglyMeasurable]
    rw [he]
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  simp_rw [flagLaw_eq]
  exact ((hφ.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right' (ν := volume)).comp
    volume_flagMatrix.measurable

/-! ### From finite Fourier mass to a density -/

def flagNormalizer (d : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2)

private theorem J_le_fourier (ν : Measure (E d)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (KPlane.J t ν ν) ≤ ENNReal.ofReal (flagNormalizer d) * flagFourierSquare ν := by
  have hN : 0 ≤ flagNormalizer d := by unfold flagNormalizer; positivity
  let F := fun ξ : E d ↦ charFun ν ξ * (starRingEnd ℂ) (charFun ν ξ) *
    ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)
  have he : ENNReal.ofReal (KPlane.J t ν ν) =
      ENNReal.ofReal (flagNormalizer d) * ‖∫ ξ, F ξ‖ₑ := by
    have h := congrArg norm (KPlane.J_eq_fourier ν ν ht)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (KPlane.J_nonneg ht ν ν),
      Complex.norm_real] at h
    change KPlane.J t ν ν = ‖flagNormalizer d‖ * ‖∫ ξ, F ξ‖ at h
    rw [Real.norm_of_nonneg hN] at h
    rw [h, ENNReal.ofReal_mul hN, ofReal_norm]
  rw [he]
  refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm F).trans ?_) _
  refine lintegral_mono fun ξ ↦ ?_
  rw [← ofReal_norm]
  unfold F
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), ← sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by norm_num))))

private theorem ball_pair_le (ν : Measure (E d)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ν (Metric.closedBall x t) ∂ν) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (KPlane.gE t ν ν) := by
  let f := fun x y : E d ↦ Real.exp (-‖x-y‖ ^ 2 / (2*t^2))
  have hf (x y) : 0 ≤ f x y := (Real.exp_pos _).le
  have hu (x y) : f x y ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hi (x) : Integrable (f x) ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono' (by unfold f; fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hf x y)]
    exact hu x y
  have h0 (x) : 0 ≤ ∫ y, f x y ∂ν := integral_nonneg (hf x)
  have hi' : Integrable (fun x ↦ ∫ y, f x y ∂ν) ν := by
    have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    refine (integrable_const (μ := ν) (ν.real univ)).mono'
      (hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    simpa using integral_mono (hi x) (integrable_const (μ := ν) (1 : ℝ)) (hu x)
  change _ ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (∫ x, ∫ y, f x y ∂ν ∂ν)
  rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ h0),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ (hf x)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one
      (μ := ν) (measurableSet_closedBall (x := x) (ε := t))]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ Metric.closedBall x t
  · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    have h : -1 ≤ -‖x-y‖ ^ 2 / (2*t^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
    unfold f
    rw [← Real.exp_add]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by linarith))
  · rw [indicator_of_notMem hy]; exact bot_le

def flagBallRatio (ν : Measure (E d)) (t : ℝ) (x : E d) : ℝ≥0∞ :=
  ν (Metric.closedBall x t) / volume (Metric.closedBall x t)

private theorem measurable_flagBallRatio (ν : Measure (E d)) [IsFiniteMeasure ν] (t : ℝ) :
    Measurable (flagBallRatio ν t) := by
  have hs : MeasurableSet {p : E d × E d | dist p.2 p.1 ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  exact (measurable_measure_prodMk_left (ν := ν) hs).div
    (measurable_measure_prodMk_left (ν := volume) hs)

def flagDensityFactor (d : ℕ) : ℝ≥0∞ :=
  (flagUnitVol d)⁻¹ * ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (flagNormalizer d)

theorem flagDensityFactor_ne_top (d : ℕ) : flagDensityFactor d ≠ ∞ := by
  have h : flagUnitVol d ≠ 0 := (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  unfold flagDensityFactor
  finiteness

private theorem flagBallRatio_le (ν : Measure (E d)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, flagBallRatio ν t x ∂ν) ≤ flagDensityFactor d * flagFourierSquare ν := by
  let v := ENNReal.ofReal (t ^ (-(d : ℝ)))
  have hvol : flagUnitVol d ≠ 0 := (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  have he (x : E d) : flagBallRatio ν t x =
      ((flagUnitVol d)⁻¹ * v) * ν (Metric.closedBall x t) := by
    have h : ENNReal.ofReal (t ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    unfold v flagBallRatio
    rw [Measure.addHaar_closedBall' volume x ht.le, finrank_euclideanSpace, Fintype.card_fin,
      div_eq_mul_inv, ENNReal.mul_inv (.inl h) (.inl ENNReal.ofReal_ne_top),
      Real.rpow_neg ht.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
    unfold flagUnitVol
    ac_rfl
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hvol)
    ENNReal.ofReal_ne_top)]
  calc
    _ ≤ (flagUnitVol d)⁻¹ * v *
        (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (KPlane.gE t ν ν)) :=
      mul_le_mul_right (ball_pair_le ν ht) _
    _ = (flagUnitVol d)⁻¹ * ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (KPlane.J t ν ν) := by
      rw [KPlane.J, ENNReal.ofReal_mul (by positivity)]
      unfold v
      ac_rfl
    _ ≤ _ := by
      rw [flagDensityFactor, mul_assoc _ (ENNReal.ofReal (flagNormalizer d))]
      exact mul_le_mul_right (J_le_fourier ν ht) _

private theorem side_tendsto_pos : Tendsto side atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_side, Eventually.of_forall side_pos⟩

private theorem inv_derivative_le (ν : Measure (E d)) [IsFiniteMeasure ν] :
    (∫⁻ x, (volume.rnDeriv ν x)⁻¹ ∂ν) ≤ flagDensityFactor d * flagFourierSquare ν := by
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ flagBallRatio ν (side n) x) atTop
      (𝓝 (volume.rnDeriv ν x)⁻¹) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume ν] with x hx
    refine (hx.comp side_tendsto_pos).inv.congr' (Eventually.of_forall fun n ↦ ?_)
    exact ENNReal.inv_div (.inl (measure_ne_top _ _))
      (.inr (Metric.measure_closedBall_pos volume _ (side_pos n)).ne')
  calc
    _ = ∫⁻ x, liminf (fun n ↦ flagBallRatio ν (side n) x) atTop ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with x hx using hx.liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, flagBallRatio ν (side n) x ∂ν) atTop :=
      lintegral_liminf_le fun n ↦ measurable_flagBallRatio ν (side n)
    _ ≤ _ := liminf_le_of_frequently_le' (.of_forall fun n ↦ flagBallRatio_le ν (side_pos n))

/-- Dyadic differentiation gives a concrete representative, so the choice of
density can be made measurably in all the parameters. -/
def flagDensityFin (ν : Measure (E d)) (x : E d) : ℝ :=
  (liminf (fun n ↦ flagBallRatio ν (side n) x) atTop).toReal

theorem measurable_flagDensityFin (ν : Measure (E d)) [IsFiniteMeasure ν] :
    Measurable (flagDensityFin ν) :=
  (Measurable.liminf fun n ↦ measurable_flagBallRatio ν (side n)).ennreal_toReal

private theorem densityFin_eq_rnDeriv (ν : Measure (E d)) [IsFiniteMeasure ν] :
    (fun x ↦ ENNReal.ofReal (flagDensityFin ν x)) =ᵐ[volume] ν.rnDeriv volume := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, Measure.rnDeriv_ne_top ν volume]
    with x hx hx'
  have h : Tendsto (fun n ↦ flagBallRatio ν (side n) x) atTop
      (𝓝 (ν.rnDeriv volume x)) := hx.comp side_tendsto_pos
  rw [flagDensityFin, h.liminf_eq, ENNReal.ofReal_toReal hx']

/-- Finiteness of the inverse derivative integral rules out a singular part.
The same integral is then the squared norm of the density. -/
private theorem densityFin_of_fourier (ν : Measure (E d)) [IsFiniteMeasure ν]
    (hν : flagFourierSquare ν ≠ ∞) :
    ν = volume.withDensity (fun x ↦ ENNReal.ofReal (flagDensityFin ν x)) ∧
    (∫⁻ x, ENNReal.ofReal (flagDensityFin ν x) ^ 2) ≤ flagDensityFactor d * flagFourierSquare ν := by
  have h := inv_derivative_le ν
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (flagDensityFactor_ne_top d) hν) h
  have hpos : ∀ᵐ x ∂ν, volume.rnDeriv ν x ≠ 0 := by
    filter_upwards [ae_lt_top (Measure.measurable_rnDeriv volume ν).inv hfin] with x hx
    exact ENNReal.inv_ne_top.mp hx.ne
  have hac : ν ≪ volume :=
    (withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable hpos).trans
      (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _))
  have he := densityFin_eq_rnDeriv ν
  refine ⟨((withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq ν volume hac)).symm, ?_⟩
  calc
    _ = ∫⁻ x, ν.rnDeriv volume x * ν.rnDeriv volume x := by
      refine lintegral_congr_ae ?_
      filter_upwards [he] with x hx
      rw [hx, sq]
    _ = ∫⁻ x, ν.rnDeriv volume x ∂ν :=
      lintegral_rnDeriv_mul hac (Measure.measurable_rnDeriv _ _).aemeasurable
    _ = ∫⁻ x, (volume.rnDeriv ν x)⁻¹ ∂ν := lintegral_congr_ae (Measure.inv_rnDeriv' hac).symm
    _ ≤ _ := h

/-- A nonnegative representative in the original, unglued product coordinates. -/
def projectFlagDensity (μ : Measure (Z k m)) (p : Mat k m × Mat k q) (x : E m × E q) : ℝ :=
  flagDensityFin (flagLaw μ p) (flagCoords x)

theorem projectFlagDensity_nonneg (μ : Measure (Z k m)) (p : Mat k m × Mat k q) (x : E m × E q) :
    0 ≤ projectFlagDensity μ p x := ENNReal.toReal_nonneg

private theorem measurable_density_map {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (F : Y → X → E d)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun u : Y × E d ↦ flagDensityFin (ν.map (F u.1)) u.2) := by
  have hratio (n : ℕ) :
      Measurable (fun u : Y × E d ↦ flagBallRatio (ν.map (F u.1)) (side n) u.2) := by
    let S := {z : (Y × E d) × X | dist (F z.1.1 z.2) z.1.2 ≤ side n}
    have hS : MeasurableSet S :=
      measurableSet_le ((hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
        (measurable_snd.comp measurable_fst)) measurable_const
    have h1 : Measurable (fun u : Y × E d ↦ ν.map (F u.1) (Metric.closedBall u.2 (side n))) := by
      have h (u : Y × E d) : ν.map (F u.1) (Metric.closedBall u.2 (side n)) =
          ν (Prod.mk u ⁻¹' S) := Measure.map_apply
            (hF.comp (measurable_const.prodMk measurable_id)) measurableSet_closedBall
      simp_rw [h]
      exact measurable_measure_prodMk_left hS
    have h2 : Measurable (fun x : E d ↦ volume (Metric.closedBall x (side n))) :=
      measurable_measure_prodMk_left (s := {z : E d × E d | dist z.2 z.1 ≤ side n})
        (measurableSet_le (by fun_prop) measurable_const)
    exact h1.div (h2.comp measurable_snd)
  exact (Measurable.liminf hratio).ennreal_toReal

theorem measurable_projectFlagDensity (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun u : (Mat k m × Mat k q) × (E m × E q) ↦ projectFlagDensity μ u.1 u.2) := by
  let f : (Mat k m × Mat k q) × (E m × E q) → Mat k (m+q) × E (m+q) :=
    Prod.map flagMatrix flagCoords
  have hf : Measurable f := volume_flagMatrix.measurable.prodMap continuous_flagCoords.measurable
  let g := fun z : Mat k (m+q) × E (m+q) ↦
    flagDensityFin ((μ.map (flagLift q)).map (PA z.1)) z.2
  have hg : Measurable g :=
    measurable_density_map (μ.map (flagLift q)) PA continuous_PA.measurable
  have he : (fun u : (Mat k m × Mat k q) × (E m × E q) ↦ projectFlagDensity μ u.1 u.2) =
      g ∘ f := by
    funext u
    exact congrArg (fun ν ↦ flagDensityFin ν (flagCoords u.2)) (flagLaw_eq μ u.1)
  rw [he]
  exact hg.comp hf

private theorem coords_embedding : MeasurableEmbedding (flagCoords (m := m) (q := q)) :=
  (glueMK m q).toHomeomorph.measurableEmbedding.comp (Homeomorph.prodComm _ _).measurableEmbedding

private theorem projectFlagDensity_sq (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (p : Mat k m × Mat k q) :
    eLpNorm (projectFlagDensity μ p) 2 volume ^ 2 =
      ∫⁻ x, ENNReal.ofReal (flagDensityFin (flagLaw μ p) x) ^ 2 := by
  have hm := measurable_flagDensityFin (flagLaw μ p)
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num)
    (hm.comp continuous_flagCoords.measurable).aestronglyMeasurable
  have h' : eLpNorm (projectFlagDensity μ p) 2 volume ^ 2 =
      ∫⁻ x, ‖projectFlagDensity μ p x‖ₑ ^ 2 := by
    norm_num [ENNReal.rpow_two] at h
    exact h
  rw [h']
  simp_rw [Real.eNorm_eq_ofReal (projectFlagDensity_nonneg μ p _)]
  exact volume_flagCoords.lintegral_comp (hm.ennreal_ofReal.pow_const 2)

/-- Pointwise density and norm estimate whenever the Fourier square is finite. -/
theorem projectFlag_of_fourier (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (p : Mat k m × Mat k q) (hf : flagFourierSquare (flagLaw μ p) ≠ ∞) :
    μ.map (projectFlag p.1 p.2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (projectFlagDensity μ p x)) ∧
    MemLp (projectFlagDensity μ p) 2 volume ∧
    eLpNorm (projectFlagDensity μ p) 2 volume ^ 2 ≤
      flagDensityFactor (m+q) * flagFourierSquare (flagLaw μ p) := by
  obtain ⟨hν,hsq⟩ := densityFin_of_fourier (flagLaw μ p) hf
  rw [← projectFlagDensity_sq μ p] at hsq
  have hm := measurable_flagDensityFin (flagLaw μ p)
  refine ⟨?_, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr ?_), hsq⟩
  · apply coords_embedding.map_injective
    change flagLaw μ p = _
    rw [hν]
    ext S hS
    rw [Measure.map_apply continuous_flagCoords.measurable hS, withDensity_apply _ hS,
      withDensity_apply _ (continuous_flagCoords.measurable hS)]
    exact (volume_flagCoords.setLIntegral_comp_preimage hS hm.ennreal_ofReal).symm
  · have h := ne_top_of_le_ne_top (ENNReal.mul_ne_top (flagDensityFactor_ne_top _) hf) hsq
    exact (ENNReal.pow_ne_top_iff.mp h).resolve_right (by decide)

theorem measurable_projectFlagDensity_sq (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun p : Mat k m × Mat k q ↦ eLpNorm (projectFlagDensity μ p) 2 volume ^ 2) := by
  have he (p : Mat k m × Mat k q) : eLpNorm (projectFlagDensity μ p) 2 volume ^ 2 =
      ∫⁻ x, ENNReal.ofReal (projectFlagDensity μ p x) ^ 2 := by
    rw [projectFlagDensity_sq]
    exact (volume_flagCoords.lintegral_comp
      ((measurable_flagDensityFin (flagLaw μ p)).ennreal_ofReal.pow_const 2)).symm
  simp_rw [he]
  exact ((measurable_projectFlagDensity μ).ennreal_ofReal.pow_const 2).lintegral_prod_right'

private theorem supercritical_zero {s G : ℝ} (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hs : ((k+m : ℕ) : ℝ) < s) (hG : 0 ≤ G) (hg : AllScaleBallBound μ s G) : μ = 0 := by
  by_contra hμ
  have hp : μ (⋃ n : ℕ, Metric.closedBall (0 : Z k m) n) ≠ 0 := by
    rw [Metric.iUnion_closedBall_nat]
    exact fun h ↦ hμ (Measure.measure_univ_eq_zero.mp h)
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hp
  let C := max G (μ univ).toReal
  have hC : 0 ≤ C := hG.trans (le_max_left _ _)
  have hmass : μ univ ≤ ENNReal.ofReal C := by
    exact (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hball : AllScaleBallBound μ s C := fun t ht ht1 x ↦ (hg t ht ht1 x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hd : ENNReal.ofReal s ≤ dimH (univ : Set (Z k m)) := by
    refine (le_dimH_of_ae_spatialCube_bound μ _ (isCompact_closedBall _ _) hn s ?_).trans
      (dimH_mono (subset_univ _))
    refine ae_of_all _ fun x z hz ↦ ?_
    filter_upwards [absorb_constant (C := C * (Real.sqrt (max k m)+1)^s) hz] with l hl
    exact (cube_growth ((Nat.cast_nonneg _).trans hs.le) hC hmass hball l x).trans hl
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hd
  exact (ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg _).trans_lt hs) |>.mpr hs).not_ge
    (by simpa only [ENNReal.ofReal_natCast] using hd)

/-- In dimension zero the whole frequency space is the closed unit ball. -/
private theorem zeroDim_fourier (hd : d = 0) (ν : Measure (E d)) [IsFiniteMeasure ν] :
    flagFourierSquare ν ≤ (ν univ)^2 * flagUnitVol d := by
  subst d
  have h : Metric.closedBall (0 : E 0) 1 = univ := by
    ext x
    simp [Subsingleton.elim x (0 : E 0)]
  unfold flagUnitVol flagFourierSquare
  rw [h, ← lintegral_const]
  refine lintegral_mono fun ξ ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)).trans ?_
  rw [ENNReal.ofReal_pow measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem flagLaw_mono {B B' : ℝ} (h : B ≤ B') :
    (matrixLaw k m B).prod (matrixLaw k q B) ≤ (matrixLaw k m B').prod (matrixLaw k q B') := by
  have : IsFiniteMeasure (matrixLaw k q B') := matrixLaw_isFinite _ _ _
  have hle (r : ℕ) : matrixLaw k r B ≤ matrixLaw k r B' := by
    unfold matrixLaw
    refine Measure.restrict_mono_set _ ?_
    intro A hA i j
    exact (hA i j).trans h
  exact Measure.prod_mono (hle m) (hle q)

private theorem flag_fourier_general (k : ℕ) (B : ℝ) {s : ℝ}
    (hs : ((m+q : ℕ) : ℝ) < s) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (G : ℝ),
      0 ≤ G → AllScaleBallBound μ s G →
      (∫⁻ p, flagFourierSquare (flagLaw μ p) ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        K * (μ univ)^2 + L * ENNReal.ofReal G * μ univ := by
  by_cases hd : 1 ≤ m+q
  · by_cases hk : 1 ≤ k
    · obtain ⟨K,L,hK,hL,h⟩ := projectFlag_fourier hk hd
        (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hs
      exact ⟨K,L,hK,hL,fun μ _ G hG hg ↦
        (lintegral_mono' (flagLaw_mono (le_max_left B 1)) le_rfl).trans (h μ G hG hg)⟩
    · refine ⟨0,0,by simp,by simp,?_⟩
      intro μ _ G hG hg
      have hkm : ((k+m : ℕ) : ℝ) < s := lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hs
      rw [supercritical_zero μ hkm hG hg]
      simp [flagLaw, flagFourierSquare, charFun_apply]
  · let π₀ := (matrixLaw k m B).prod (matrixLaw k q B)
    have : IsFiniteMeasure (matrixLaw k m B) := matrixLaw_isFinite _ _ _
    have : IsFiniteMeasure (matrixLaw k q B) := matrixLaw_isFinite _ _ _
    refine ⟨flagUnitVol (m+q) * π₀ univ,0,
      ENNReal.mul_ne_top (flagUnitVol_ne_top _) (measure_ne_top _ _), by simp, ?_⟩
    intro μ _ G _ _
    calc
      _ ≤ ∫⁻ _p, (μ univ)^2 * flagUnitVol (m+q) ∂π₀ := by
        refine lintegral_mono fun p ↦ ?_
        simpa only [flagLaw_univ] using zeroDim_fourier (by omega : m+q = 0) (flagLaw μ p)
      _ = _ := by rw [lintegral_const, zero_mul, zero_mul, add_zero]; ac_rfl

/-- Almost-everywhere L² projection theorem for the flag family. The measures on
the two parameter boxes are unnormalized Lebesgue measures. The two finite
constants are uniform over sources with the stated mass and growth. -/
theorem projectFlag_L2 (k : ℕ) (B : ℝ) {s : ℝ}
    (hs : ((m+q : ℕ) : ℝ) < s) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (G : ℝ),
      0 ≤ G → AllScaleBallBound μ s G →
      (∀ᵐ p ∂((matrixLaw k m B).prod (matrixLaw k q B)),
        μ.map (projectFlag p.1 p.2) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (projectFlagDensity μ p x)) ∧
        MemLp (projectFlagDensity μ p) 2 volume) ∧
      (∫⁻ p, eLpNorm (projectFlagDensity μ p) 2 volume ^ 2
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
          K * (μ univ)^2 + L * ENNReal.ofReal G * μ univ := by
  obtain ⟨K,L,hK,hL,h⟩ := flag_fourier_general k B hs
  have hc := flagDensityFactor_ne_top (m+q)
  refine ⟨flagDensityFactor (m+q) * K, flagDensityFactor (m+q) * L,
    ENNReal.mul_ne_top hc hK, ENNReal.mul_ne_top hc hL, ?_⟩
  intro μ _ G hG hg
  have hfin := ne_top_of_le_ne_top (by finiteness) (h μ G hG hg)
  have ha := ae_lt_top (measurable_flagFourierSquare μ) hfin
  constructor
  · filter_upwards [ha] with p hp
    obtain ⟨he,hi,_⟩ := projectFlag_of_fourier μ p hp.ne
    exact ⟨he,hi⟩
  · calc
      _ ≤ ∫⁻ p, flagDensityFactor (m+q) * flagFourierSquare (flagLaw μ p)
          ∂((matrixLaw k m B).prod (matrixLaw k q B)) := by
        apply lintegral_mono_ae
        filter_upwards [ha] with p hp using (projectFlag_of_fourier μ p hp.ne).2.2
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ hc]
        refine (mul_le_mul_right (h μ G hG hg) _).trans_eq ?_
        rw [mul_add]
        simp only [mul_assoc]

/-- Squared characteristic function above the reciprocal square root of
the given side. This split pays for clipping by a Lipschitz function. -/
def flagFourierTail (ν : Measure (E d)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in {ξ | 1 ≤ t * ‖ξ‖ ^ 2}, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2)

private theorem high_scale_factor {t r x δ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx : 0 ≤ x) (hξ : 1 ≤ t * x^2) (hu : r*x ≤ 2) (hδ : 0 < δ) :
    1 ≤ (4:ℝ)^δ * t^δ * r^(-(2*δ)) := by
  have h : r^2 ≤ 4*t := by
    calc
      _ ≤ r^2 * (t * x^2) := le_mul_of_one_le_right (sq_nonneg _) hξ
      _ = (r*x)^2 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hr.le hx]) ht.le
  rw [← Real.mul_rpow (by positivity) ht.le,Real.rpow_neg hr.le,
    Real.rpow_mul hr.le,Real.rpow_two,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow (sq_nonneg _) h hδ.le)

theorem flagFourierTail_le (hd : 1 ≤ d) (M : ℕ) (ν : Measure (E d)) [IsFiniteMeasure ν]
    {t δ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hδ : 0 < δ) :
    flagFourierTail ν t ≤ ENNReal.ofReal (Real.exp 2 * 4^δ * t^δ) *
      ∑' n, ENNReal.ofReal (side n ^ (-(2*δ))) * ENNReal.ofReal (KPlane.SE M (side n) ν) := by
  let F := fun n ξ ↦ ENNReal.ofReal (side n ^ (-(2*δ))) *
    ENNReal.ofReal (spectralTerm M (side n) ν ξ)
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_const.mul (measurable_spectralTerm _ _ _).ennreal_ofReal
  have hE (n : ℕ) : (∫⁻ ξ, F n ξ) =
      ENNReal.ofReal (side n ^ (-(2*δ))) * ENNReal.ofReal (KPlane.SE M (side n) ν) := by
    unfold F
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (_ * ·) (ofReal_integral_eq_lintegral_ofReal
      (integrable_spectralTerm hd M (side_pos n) ν)
      (ae_of_all _ fun ξ ↦ by unfold spectralTerm; positivity)).symm
  simp_rw [← hE]
  rw [← lintegral_tsum (fun i ↦ (hF i).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs : MeasurableSet {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2} :=
    measurableSet_le measurable_const (measurable_const.mul (measurable_id.norm.pow_const 2))
  refine le_trans ?_ (setLIntegral_le_lintegral {ξ | 1 ≤ t * ‖ξ‖ ^ 2} _)
  refine setLIntegral_mono' hs fun ξ hξ ↦ ?_
  change 1 ≤ t * ‖ξ‖ ^ 2 at hξ
  have hx : 1 ≤ ‖ξ‖ := by
    nlinarith [norm_nonneg ξ, mul_le_of_le_one_left (sq_nonneg ‖ξ‖) ht']
  obtain ⟨n,hu,hn⟩ := spectralTerm_lower M ν ξ hx
  refine le_trans ?_ (mul_le_mul_right (le_tsum (fun i ↦ F i ξ) n) _)
  have hside := side_pos n
  have hh := high_scale_factor ht hside (norm_nonneg ξ) hξ hu hδ
  unfold F
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ spectralTerm M (side n) ν ξ := by unfold spectralTerm; positivity
  refine hn.trans ((le_mul_of_one_le_right (by positivity) hh).trans_eq ?_)
  ring

theorem projectFlag_tail (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B s δ : ℝ}
    (hb : 0 < B) (hδ : 0 < δ) (hs : ((m+q : ℕ) : ℝ)+2*δ < s) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (G : ℝ),
      0 ≤ G → AllScaleBallBound μ s G → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      (∫⁻ p, flagFourierTail (flagLaw μ p) t ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        L * ENNReal.ofReal G * μ univ * ENNReal.ofReal (t^δ) := by
  obtain ⟨S,hS,hSE⟩ := projectFlag_SE hk hd hb
  let a := s - ((m+q : ℕ) : ℝ) - 2*δ
  have ha : 0 < a := by unfold a; linarith
  let C := Real.exp 2 * 4^δ
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal (dyadicPowerConst a) * ENNReal.ofReal S,
    by finiteness, ?_⟩
  intro μ _ G hG hg t ht ht1
  refine (lintegral_mono fun p ↦ flagFourierTail_le hd (k+m+q) (flagLaw μ p) ht ht1 hδ).trans ?_
  have hm (n : ℕ) : Measurable (fun p : Mat k m × Mat k q ↦
      ENNReal.ofReal (side n ^ (-(2*δ))) * ENNReal.ofReal (KPlane.SE (k+m+q) (side n) (flagLaw μ p))) :=
    measurable_const.mul (measurable_flag_SE μ _ (side n)).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC,
    lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
  suffices hbnd : (∑' n, ∫⁻ p, ENNReal.ofReal (side n ^ (-(2*δ))) *
      ENNReal.ofReal (KPlane.SE (k+m+q) (side n) (flagLaw μ p))
      ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
      ENNReal.ofReal (dyadicPowerConst a) * (ENNReal.ofReal S * ENNReal.ofReal G * μ univ) by
    exact (mul_le_mul_right hbnd _).trans_eq (by unfold C; ac_rfl)
  calc
    _ ≤ ∑' n, ENNReal.ofReal (side n ^ a) *
        (ENNReal.ofReal S * ENNReal.ofReal G * μ univ) := by
      refine tsum_le_tsum fun n ↦ ?_
      have hr := side_pos n
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hSE μ (side n) (G * side n ^ s) hr (by positivity)
        (hg _ hr (side_le_one n))) _).trans_eq ?_
      have h : side n ^ (-(2*δ)) * (S * side n ^ (-((m+q : ℕ) : ℝ)) * (G * side n ^ s)) =
          side n ^ a * (S * G) := by
        rw [show a = -(2*δ) + (-((m+q : ℕ) : ℝ) + s) by unfold a; ring,
          Real.rpow_add hr, Real.rpow_add hr]
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hS]
      simp only [mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ Real.rpow_nonneg (side_pos n).le _) (hasSum_side_rpow ha).summable,
        (hasSum_side_rpow ha).tsum_eq]

end NullSections
