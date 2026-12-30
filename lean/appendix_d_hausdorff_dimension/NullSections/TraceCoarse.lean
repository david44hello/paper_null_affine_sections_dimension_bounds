-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.BandTrace

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Spatial estimates for coarse weighted heat bands -/

open scoped FourierTransform Real ContDiff

variable {k m : ℕ}

namespace TraceCoarse

/-! The rescaled heat time stays in a compact interval. All frequency derivatives
are jointly smooth and vanish outside a common compact set in frequency space. -/

private theorem smooth_jet {F : ℝ → E m → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E m ↦ iteratedFDeriv ℝ j (F p.1) p.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (E m) ℂ).symm.contDiff.comp hF
  | succ j ih =>
    let G := fun p : ℝ × E m ↦ iteratedFDeriv ℝ j (F p.1)
    have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
      ih.comp (f := fun q : (ℝ × E m) × E m ↦ (q.1.1, q.2)) (by fun_prop)
    have hd := ContDiff.fderiv (f := G) (g := Prod.snd) hG contDiff_snd (n := ∞) (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ E m) ℂ).symm.contDiff.comp hd

private theorem uniform_fourier_pow {F : ℝ → E m → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) {K : Set (E m)} (hK : IsCompact K)
    (hs : ∀ a, tsupport (F a) ⊆ K) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ z : E m, ‖z‖ ^ D * ‖𝓕 (F a) z‖ ≤ C := by
  let J (p : ℕ × ℕ) (a : ℝ) (ξ : E m) :=
    ‖ξ‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (F a) ξ‖
  have hc (p : ℕ × ℕ) : Continuous (Function.uncurry (J p)) :=
    (continuous_snd.norm.pow _).mul (smooth_jet hF p.2).continuous.norm
  have hz (p : ℕ × ℕ) (a : ℝ) (ξ : E m) (hx : ξ ∉ K) : J p a ξ = 0 := by
    have h : iteratedFDeriv ℝ p.2 (F a) ξ = 0 := by
      by_contra hne
      exact hx (hs a (support_iteratedFDeriv_subset p.2 hne))
    simp [J, h]
  have hi (a : ℝ) (p : ℕ × ℕ) : Integrable (J p a) := by
    refine (Continuous.uncurry_left (f := J p) a (hc p)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK ?_)
    exact hz p a
  let S (a : ℝ) := (2 : ℝ) ^ D *
    ∑ p ∈ Finset.range 1 ×ˢ Finset.range (D + 1), ∫ ξ, J p a ξ
  have hS : ContinuousOn S (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦ ?_)
    exact continuousOn_integral_of_compact_support (f := J p) hK
      (hc p).continuousOn (fun a ξ _ ↦ hz p a ξ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro a ha z
  have hd : ContDiff ℝ ∞ (F a) :=
    hF.comp (f := fun ξ : E m ↦ (a, ξ)) (by fun_prop)
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (k := 0) (n := D) hd
    (fun i j _ _ ↦ hi a (i, j)) (K := ⊤) le_top le_top z
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero,
    mul_zero, zero_add] at h
  exact h.trans ((le_abs_self (S a)).trans ((hM a ha).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))

/-- The integral in the angular frequency convention, before normalization. -/
def angular (f : E m → ℂ) (x : E m) : ℂ :=
  ∫ ξ, f ξ * Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)

private theorem angular_eq (f : E m → ℂ) (x : E m) :
    angular f x = 𝓕 f ((-2 * π)⁻¹ • x) := by
  rw [angular, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, mul_inv_cancel_left₀ (by positivity : -2 * π ≠ 0),
    real_inner_comm, smul_eq_mul, mul_comm]

private theorem angular_bound {F : ℝ → E m → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) {K : Set (E m)} (hK : IsCompact K)
    (hs : ∀ a, tsupport (F a) ⊆ K) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ x : E m,
      (1 + ‖x‖) ^ D * ‖angular (F a) x‖ ≤ C := by
  obtain ⟨C, hC, h0⟩ := uniform_fourier_pow hF hK hs 0
  obtain ⟨M, hM, hD⟩ := uniform_fourier_pow hF hK hs D
  refine ⟨(1 + 2 * π) ^ D * (C + M), by positivity, ?_⟩
  intro a ha x
  rw [angular_eq]
  let z := (-2 * π)⁻¹ • x
  have hx : ‖x‖ = 2 * π * ‖z‖ := by
    have he : (-2 * π) • z = x := smul_inv_smul₀ (by positivity : -2 * π ≠ 0) x
    calc
      ‖x‖ = ‖(-2 * π) • z‖ := congrArg norm he.symm
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rcases le_total ‖z‖ 1 with hz | hz
  · have hb := h0 a ha z
    rw [pow_zero, one_mul] at hb
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ D)
      (hb.trans (le_add_of_nonneg_right hM.le)) (norm_nonneg _) (by positivity)
    rw [hx]
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) hz) _
  · calc
      _ ≤ ((1 + 2 * π) * ‖z‖) ^ D * ‖𝓕 (F a) z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        rw [hx, add_mul, one_mul]
        exact add_le_add_left hz _
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hD a ha z).trans (le_add_of_nonneg_left hC.le)) (by positivity)

private def amplitude (L : List (Fin m)) (φ : E m → ℝ) (a : ℝ) (ξ : E m) : ℂ :=
  (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod * (φ ξ : ℂ) *
    (Real.exp (-(a * ‖ξ‖ ^ 2) / 2) : ℂ)

private theorem amplitude_bound (L : List (Fin m)) {φ : E m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ x : E m,
      (1 + ‖x‖) ^ D * ‖angular (amplitude L φ a) x‖ ≤ C := by
  apply angular_bound _ (show IsCompact (tsupport φ) from hs)
  · intro a
    apply closure_mono
    intro ξ hξ
    contrapose hξ
    simp only [Function.mem_support, ne_eq, not_not] at hξ ⊢
    simp [amplitude, hξ]
  · have hp : ContDiff ℝ ∞ (fun ξ : E m ↦ (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod) := by
      induction L with
      | nil => exact contDiff_const (c := (1 : ℂ))
      | cons i L ih =>
        have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
        exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi)).mul ih
    have he : ContDiff ℝ ∞ (fun p : ℝ × E m ↦ Real.exp (-(p.1 * ‖p.2‖ ^ 2) / 2)) :=
      ((contDiff_fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).neg.div_const _).exp
    exact ((hp.mul (Complex.ofRealCLM.contDiff.comp hφ)).comp contDiff_snd).mul
      (Complex.ofRealCLM.contDiff.comp he)

/-- Two unit scale cutoffs suffice, including the low frequency ball. -/
private def annular (ξ : E m) : ℝ := cutoffChi ξ - cutoffChi ((2 : ℝ) • ξ)

private theorem profile_bound (L : List (Fin m)) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), a ∈ Icc (0 : ℝ) 1 → ∀ x : E m,
      (1 + ‖x‖) ^ D * ‖angular (amplitude L (if n = 0 then cutoffChi else annular) a) x‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (annular (m := m)) :=
    contDiff_cutoffChi.sub (contDiff_cutoffChi.comp
      (f := fun ξ : E m ↦ (2 : ℝ) • ξ) (by fun_prop))
  have hs : HasCompactSupport (annular (m := m)) := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 2)
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    have hh : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    rw [annular, cutoffChi_zero hξ.le, cutoffChi_zero hh, sub_self]
  obtain ⟨C, hC, hc⟩ := amplitude_bound L contDiff_cutoffChi hasCompactSupport_cutoffChi D
  obtain ⟨M, hM, hm⟩ := amplitude_bound L hd hs D
  refine ⟨max C M, lt_max_of_lt_left hC, ?_⟩
  intro n a ha x
  split
  · exact (hc a ha x).trans (le_max_left _ _)
  · exact (hm a ha x).trans (le_max_right _ _)

private theorem prod_scale (L : List (Fin m)) (t : ℝ) (ξ : E m) :
    (L.map (fun i ↦ Complex.I * ((t • ξ) i : ℂ))).prod =
      (t : ℂ) ^ L.length * (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, pow_succ]
    ring

private theorem cutoff_scale (n : ℕ) (ξ : E m) :
    (if n = 0 then cutoffChi else annular) (side n • ξ) = dyadicCutoff n ξ := by
  cases n with
  | zero => simp [dyadicCutoff, side]
  | succ n =>
    have hs : 2 * side (n + 1) = side n := by
      simp only [side, zpow_neg, zpow_natCast, pow_succ]
      field_simp
    simp only [Nat.succ_ne_zero, ite_false, annular, smul_smul, hs, dyadicCutoff]

private theorem kernel_scale (L : List (Fin m)) (n : ℕ) (u : ℝ) (x : E m) :
    angular (traceBandMultiplier L n u) x =
    ((side n ^ L.length)⁻¹ * (side n ^ m)⁻¹) •
      angular (amplitude L (if n = 0 then cutoffChi else annular) (u / side n ^ 2))
        ((side n)⁻¹ • x) := by
  have ht := side_pos n
  let F := amplitude L (if n = 0 then cutoffChi else annular) (u / side n ^ 2)
  let f (ξ : E m) := F ξ * Complex.exp ((inner ℝ ((side n)⁻¹ • x) ξ : ℂ) * Complex.I)
  have he (ξ : E m) : traceBandMultiplier L n u ξ *
      Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) = (side n ^ L.length)⁻¹ • f (side n • ξ) := by
    have hh : u / side n ^ 2 * ‖side n • ξ‖ ^ 2 = u * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      field_simp
    dsimp only [f, F, amplitude, traceBandMultiplier]
    rw [prod_scale, cutoff_scale, hh, real_inner_smul_left, inner_smul_right,
      inv_mul_cancel_left₀ ht.ne', Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero L.length
      (Complex.ofReal_ne_zero.mpr ht.ne'))]
  unfold angular
  simp_rw [he]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ f (side n) (hR := ht.le),
    finrank_euclideanSpace_fin, smul_smul]

/-- Arbitrary polynomial decay with both dilation factors explicit, uniform in
the normalized heat time and including level zero. -/
theorem kernel_decay (L : List (Fin m)) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ side n ^ 2 → ∀ x : E m,
      (1 + ‖(side n)⁻¹ • x‖) ^ D * ‖angular (traceBandMultiplier L n u) x‖ ≤
        (side n ^ L.length)⁻¹ * (side n ^ m)⁻¹ * C := by
  obtain ⟨C, hC, hc⟩ := profile_bound L D
  refine ⟨C, hC, ?_⟩
  intro n u hu ht x
  have h := side_pos n
  have ha : u / side n ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr ht⟩
  rw [kernel_scale, norm_smul ((side n ^ L.length)⁻¹ * (side n ^ m)⁻¹),
    Real.norm_of_nonneg (by positivity), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc n _ ha _) (by positivity)

/-! ### Continuous averaging of vertical centers

A point over the horizontal closed ball belongs to the spatial ball centered at
`(y₀,z)` for a set of `z` of volume exactly `R^m` times the unit ball volume.
This gives the required spatial concentration directly by Fubini. -/

private def unitVol (m : ℕ) := volume.real (Metric.ball (0 : E m) 1)

private theorem unitVol_pos (m : ℕ) : 0 < unitVol m :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E m) one_pos).ne'
    measure_ball_lt_top.ne

private theorem vertical_average {μ : Measure (Z k m)} [IsFiniteMeasure μ]
    {R X : ℝ} (hR : 0 < R) (hX : 0 ≤ X)
    (hb : ∀ p, μ (Metric.closedBall p R) ≤ ENNReal.ofReal X)
    (y₀ : E k) {g : E m → ℝ} (hg : Integrable g) (hg₀ : ∀ z, 0 ≤ g z)
    (f : Z k m → ℂ) (hs : ∀ y, f y ≠ 0 → ‖y.1 - y₀‖ ≤ R)
    (hfg : ∀ y, f y ≠ 0 → ∀ z, ‖y.2 - z‖ ≤ R → ‖f y‖ ≤ g z) :
    R ^ m * unitVol m * ‖∫ y, f y ∂μ‖ ≤ X * ∫ z, g z := by
  let H (y : Z k m) (z : E m) :=
    (Metric.closedBall (y₀, z) R).indicator (fun _ : Z k m ↦ g z) y
  have hH : Integrable (Function.uncurry H) (μ.prod volume) := by
    let S := {p : Z k m × E m | dist p.1 (y₀, p.2) ≤ R}
    have hS : MeasurableSet S :=
      measurableSet_le (measurable_fst.dist (measurable_const.prodMk measurable_snd))
        measurable_const
    exact (hg.comp_snd μ).indicator hS
  have hrow (y : Z k m) : R ^ m * unitVol m * ‖f y‖ ≤ ∫ z, H y z := by
    have hi : Integrable (H y) := by
      have hs' : MeasurableSet {z : E m | dist y (y₀, z) ≤ R} :=
        measurableSet_le (measurable_const.dist (measurable_const.prodMk measurable_id))
          measurable_const
      exact hg.indicator hs'
    have hnn (z : E m) : 0 ≤ H y z :=
      Set.indicator_nonneg (fun _ _ ↦ hg₀ z) _
    have hvol : volume.real (Metric.closedBall y.2 R) = R ^ m * unitVol m := by
      rw [Measure.addHaar_real_closedBall volume _ hR.le, finrank_euclideanSpace_fin]
      rfl
    rw [← hvol, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_closedBall]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z) hi
      (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Metric.closedBall y.2 R
    · rw [Set.indicator_of_mem hz]
      by_cases hy : f y = 0
      · rw [hy, norm_zero]
        exact hnn z
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hz
      have hmem : y ∈ Metric.closedBall (y₀, z) R := by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_le (hs y hy) hz
      unfold H
      rw [Set.indicator_of_mem hmem]
      exact hfg y hy z hz
    · rw [Set.indicator_of_notMem hz]
      exact hnn z
  have hc (z : E m) : (∫ y, H y z ∂μ) ≤ X * g z := by
    unfold H
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hg₀ z)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb (y₀, z))).trans_eq
      (ENNReal.toReal_ofReal hX)
  have hv := unitVol_pos m
  calc
    _ ≤ R ^ m * unitVol m * ∫ y, ‖f y‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ y, R ^ m * unitVol m * ‖f y‖ ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ y, ∫ z, H y z ∂volume ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
        hH.integral_prod_left (ae_of_all _ hrow)
    _ = ∫ z, ∫ y, H y z ∂μ ∂volume := integral_integral_swap hH
    _ ≤ ∫ z, X * g z := integral_mono hH.integral_prod_right (hg.const_mul _) hc
    _ = _ := integral_const_mul _ _

private def slope (k m : ℕ) (B : ℝ) := √m * ((k : ℝ) * |B|)

private theorem slope_nonneg (k m : ℕ) (B : ℝ) : 0 ≤ slope k m B := by
  unfold slope
  positivity

private theorem matrix_bound {B : ℝ} {A : Mat k m} (hA : A ∈ matBox k m B) (x : E k) :
    ‖Matrix.toEuclideanLin A x‖ ≤ slope k m B * ‖x‖ := by
  rw [slope, mul_assoc (√m), ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ ∑ _ : Fin m, ((k : ℝ) * |B| * ‖x‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖∑ j : Fin k, A i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin k, |B| * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul ((hA i j).trans (le_abs_self B)) (PiLp.norm_apply_le x j)
            (norm_nonneg _) (abs_nonneg _)
        _ = _ := by simp [mul_assoc]
    _ = _ := by simp

private theorem center_bound {B R t : ℝ} {A : Mat k m} (hA : A ∈ matBox k m B)
    (ht : 0 < t) (hRt : R ≤ t) {y : Z k m} {y₀ : E k} {z : E m}
    (hy : ‖y.1 - y₀‖ ≤ R) (hz : ‖y.2 - z‖ ≤ R) (v : E m) :
    1 + ‖t⁻¹ • (z - (v + Matrix.toEuclideanLin A y₀))‖ ≤
      (2 + slope k m B) * (1 + ‖t⁻¹ • (v - PA A y)‖) := by
  have hs := slope_nonneg k m B
  have hdiff : ‖z - (v + Matrix.toEuclideanLin A y₀)‖ ≤
      (1 + slope k m B) * t + ‖v - PA A y‖ := by
    rw [show z - (v + Matrix.toEuclideanLin A y₀) =
      (z - y.2) + Matrix.toEuclideanLin A (y.1 - y₀) - (v - PA A y) by
        rw [PA, map_sub]; abel]
    refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
    rw [add_mul, one_mul, norm_sub_rev z]
    exact add_le_add (hz.trans hRt) ((matrix_bound hA _).trans
      (mul_le_mul_of_nonneg_left (hy.trans hRt) hs))
  have hscaled : ‖t⁻¹ • (z - (v + Matrix.toEuclideanLin A y₀))‖ ≤
      (1 + slope k m B) + ‖t⁻¹ • (v - PA A y)‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have h := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)
    rwa [mul_add, mul_comm (1 + slope k m B), inv_mul_cancel_left₀ ht.ne'] at h
  linarith [mul_nonneg (show 0 ≤ 1 + slope k m B by positivity)
    (norm_nonneg (t⁻¹ • (v - PA A y)))]


/-- The exact convolution formula for the complex integral in the band. -/
theorem convolution (Q : Chart k m) {w : Z k m → ℝ} (hw : Measurable w)
    (hb : ∀ y, |w y| ≤ 1) (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) :
    (Q.traceBand w L u n A v : ℂ) =
      ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) * ∫ y, (w y : ℂ) *
        angular (traceBandMultiplier L n u) (v - PA A y) ∂Q.avg := by
  let f := traceBandMultiplier L n u
  let G (ξ : E m) (y : Z k m) := (w y : ℂ) *
    (f ξ * Complex.exp ((inner ℝ (v - PA A y) ξ : ℂ) * Complex.I))
  have hG : Integrable (Function.uncurry G) (volume.prod Q.avg) := by
    have hc : Continuous f := continuous_traceBandMultiplier L n u
    have hi : Integrable f := hc.integrable_of_hasCompactSupport
      (hasCompactSupport_traceBandMultiplier L n u)
    have hA : Continuous (fun p : E m × Z k m ↦ PA A p.2) :=
      continuous_PA.comp (continuous_const.prodMk continuous_snd)
    have he : Continuous (fun p : E m × Z k m ↦
        Complex.exp ((inner ℝ (v - PA A p.2) p.1 : ℂ) * Complex.I)) := by fun_prop
    have hm : Measurable (Function.uncurry G) :=
      (Complex.continuous_ofReal.measurable.comp (hw.comp measurable_snd)).mul
        ((hc.comp continuous_fst).mul he).measurable
    refine (hi.norm.comp_fst Q.avg).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb p.2)
  have heq (ξ : E m) : traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ *
      Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) = ∫ y, G ξ y ∂Q.avg := by
    rw [weightedChar, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [G, f]
    rw [inner_neg_right, inner_sub_left, Complex.ofReal_sub, Complex.ofReal_neg,
      sub_eq_neg_add, add_mul, Complex.exp_add]
    ring
  rw [Q.traceBand_eq_fourier]
  simp_rw [heq]
  rw [integral_integral_swap hG]
  simp only [G, integral_const_mul, angular, f]

private def decay (x : E m) := ((1 + ‖x‖) ^ (m + 1))⁻¹

private theorem decay_pos (x : E m) : 0 < decay x := by
  unfold decay
  positivity

private theorem decay_integrable : Integrable (decay (m := m)) := by
  have h : (Module.finrank ℝ (E m) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    simp [E]
  have he (x : E m) : (1 + ‖x‖) ^ (-((m + 1 : ℕ) : ℝ)) = decay x := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, decay]
  simpa only [he] using (integrable_one_add_norm (μ := volume) h)

private theorem decay_integral {t : ℝ} (ht : 0 < t) (c : E m) :
    (∫ z, decay (t⁻¹ • (z - c))) = t ^ m * ∫ x : E m, decay x := by
  rw [integral_sub_right_eq_self (fun z ↦ decay (t⁻¹ • z)) c,
    Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le, finrank_euclideanSpace_fin,
    smul_eq_mul]

/-- Spatial concentration for any kernel with integrable polynomial decay.
The vertical average cancels the Jacobian `t⁻ᵐ` even when `R = t`. -/
theorem spatial_decay (k m : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (R X t : ℝ),
      0 < R → R ≤ t → 0 ≤ X → (∀ p, μ (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (y₀ : E k) (w : Z k m → ℝ), (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - y₀‖ ≤ R) →
      ∀ (M : ℝ) (K : E m → ℂ), 0 ≤ M →
      (∀ x, (1 + ‖t⁻¹ • x‖) ^ (m + 1) * ‖K x‖ ≤ M * (t ^ m)⁻¹) →
      ∀ A ∈ matBox k m B, ∀ v : E m,
        ‖∫ y, (w y : ℂ) * K (v - PA A y) ∂μ‖ ≤ C * M * X * (R ^ m)⁻¹ := by
  let s := (2 + slope k m B) ^ (m + 1)
  have hsl := slope_nonneg k m B
  have hs : 0 < s := by unfold s; positivity
  have hv := unitVol_pos m
  have hd : 0 < ∫ x : E m, decay x := by
    have hc : Continuous (decay (m := m)) := by
      unfold decay
      apply Continuous.inv₀
      · fun_prop
      · intro x
        exact pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne'
    exact integral_pos_of_integrable_nonneg_ne_zero hc decay_integrable
      (fun x ↦ (decay_pos x).le) (decay_pos 0).ne'
  refine ⟨s * (∫ x : E m, decay x) / unitVol m, by positivity, ?_⟩
  intro μ _ R X t hR hRt hX hball y₀ w hw hws M K hM hK A hA v
  have ht := hR.trans_le hRt
  let c := v + Matrix.toEuclideanLin A y₀
  let g (z : E m) := s * (M * (t ^ m)⁻¹) * decay (t⁻¹ • (z - c))
  have hg : Integrable g :=
    ((decay_integrable.comp_smul (inv_ne_zero ht.ne')).comp_sub_right c).const_mul _
  have hg₀ (z : E m) : 0 ≤ g z := mul_nonneg (by positivity) (decay_pos _).le
  let f (y : Z k m) := (w y : ℂ) * K (v - PA A y)
  have hfs (y : Z k m) (hy : f y ≠ 0) : ‖y.1 - y₀‖ ≤ R :=
    hws y (fun h ↦ hy (by simp [f, h]))
  have hfg (y : Z k m) (hy : f y ≠ 0) (z : E m) (hz : ‖y.2 - z‖ ≤ R) :
      ‖f y‖ ≤ g z := by
    have hf : ‖f y‖ ≤ ‖K (v - PA A y)‖ := by
      unfold f
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw y)
    have hp := pow_le_pow_left₀ (by positivity)
      (center_bound hA ht hRt (hfs y hy) hz v) (m + 1)
    rw [mul_pow] at hp
    unfold g decay
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul hp hf (norm_nonneg _) (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK _) hs.le)
  have hi := vertical_average hR hX hball y₀ hg hg₀ f hfs hfg
  unfold g at hi
  rw [integral_const_mul, decay_integral ht] at hi
  apply le_of_mul_le_mul_left _ (show 0 < R ^ m * unitVol m by positivity)
  refine hi.trans_eq ?_
  field_simp

end TraceCoarse

/-- The coarse spatial bound for a horizontally localized weighted heat trace.
The constant depends only on the dimensions, derivative list and matrix box.
All dyadic levels, including the low frequency ball at level zero, are allowed. -/
theorem traceBand_coarse (k : ℕ) (L : List (Fin m)) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (R X : ℝ),
      0 < R → R ≤ side n → 0 ≤ X →
      (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (y₀ : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - y₀‖ ≤ R) →
      ∀ (u : ℝ), 0 ≤ u → u ≤ side n ^ 2 → ∀ A ∈ matBox k m B, ∀ v : E m,
      |Q.traceBand w L u n A v| ≤
        C * X * R ^ (-(m : ℝ)) * side n ^ (-(L.length : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := TraceCoarse.kernel_decay L (m + 1)
  obtain ⟨S, hS, hs⟩ := TraceCoarse.spatial_decay k m B
  refine ⟨(2 * π) ^ (-(m : ℝ) / 2) * S * C, by positivity, ?_⟩
  intro Q n R X hR hRt hX hball y₀ w hw hb hw₀ u hu hut A hA v
  have ht := side_pos n
  have hk (x : E m) : (1 + ‖(side n)⁻¹ • x‖) ^ (m + 1) *
      ‖TraceCoarse.angular (traceBandMultiplier L n u) x‖ ≤
        (C * (side n ^ L.length)⁻¹) * (side n ^ m)⁻¹ :=
    (hc n u hu hut x).trans_eq (by ring)
  have h := hs Q.avg R X (side n) hR hRt hX hball y₀ w hb hw₀ _ _ (by positivity) hk A hA v
  rw [← Real.norm_eq_abs, ← Complex.norm_real, TraceCoarse.convolution Q hw hb,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hR.le, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end NullSections
