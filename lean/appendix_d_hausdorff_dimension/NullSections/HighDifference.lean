-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### High differences of projected characteristic functions -/

variable {k m : ℕ}

private def hdWave (A : Mat k m) (ζ : E m) (x : Z k m) : ℂ :=
  Complex.exp ((inner ℝ (PA A x) ζ : ℂ) * Complex.I)

private def hdStep (H : Mat k m) (ζ : E m) (x : Z k m) : ℂ :=
  Complex.exp ((inner ℝ (-(Matrix.toEuclideanLin H x.1)) ζ : ℂ) * Complex.I)

private def hdCoeff (N i : ℕ) : ℂ := (-1 : ℂ) ^ i * N.choose i

private theorem hdWave_shift (A H : Mat k m) (ζ : E m) (x : Z k m) (i : ℕ) :
    hdWave (A + (i : ℝ) • H) ζ x = hdWave A ζ x * hdStep H ζ x ^ i := by
  have hPA : PA (A + (i : ℝ) • H) x =
      PA A x + (i : ℝ) • (-(Matrix.toEuclideanLin H x.1)) := by
    rw [PA, PA, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_neg]
    abel
  unfold hdWave hdStep
  rw [hPA, inner_add_left, real_inner_smul_left, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, add_mul, mul_assoc, Complex.exp_add, Complex.exp_natCast_mul]

private theorem hdStep_bound {R : ℝ} (hR : 0 ≤ R) (H : Mat k m) (ζ : E m) (x : Z k m)
    (hx : x ∈ Metric.closedBall 0 R) :
    ‖1 - hdStep H ζ x‖ ≤ (Real.sqrt m * k * R) * ‖H‖ * ‖ζ‖ := by
  have hx' : ‖x.1‖ ≤ R := (norm_fst_le x).trans (by simpa using hx)
  have hmat : ‖Matrix.toEuclideanLin H x.1‖ ≤ Real.sqrt m * (k * ‖H‖ * R) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc
      _ ≤ ∑ _ : Fin m, (k * ‖H‖ * R) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖∑ j : Fin k, H i j * x.1 j‖ ≤ _
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin k, ‖H‖ * R := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (Matrix.norm_apply_le_norm H) ((PiLp.norm_apply_le x.1 j).trans hx')
              (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp [mul_assoc]
      _ = _ := by simp
  rw [hdStep, norm_sub_rev, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_right (hmat.trans_eq (by ring)) (norm_nonneg _)

private theorem hdWave_integrable (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (A : Mat k m) (ζ : E m) : Integrable (hdWave A ζ) μ := by
  have hPA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  unfold hdWave
  exact Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private theorem hdWave_integral (μ : Measure (Z k m)) (A : Mat k m) (ζ : E m) :
    (∫ x, hdWave A ζ x ∂μ) = charFun (μ.map (PA A)) ζ := by
  have hPA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  rw [charFun_apply, integral_map hPA.measurable.aemeasurable (by fun_prop)]
  rfl

private theorem hdWave_difference (N : ℕ) (A H : Mat k m) (ζ : E m) (x : Z k m) :
    hdWave A ζ x + (∑ i ∈ Finset.Icc 1 N, hdCoeff N i * hdWave (A + (i : ℝ) • H) ζ x) =
      hdWave A ζ x * (1 - hdStep H ζ x) ^ N := by
  have hidx : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow, hidx, Finset.sum_insert (by simp),
    mul_add, Finset.mul_sum]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdWave_shift, hdCoeff, ← neg_one_mul (hdStep H ζ x), mul_pow]
  ring

private theorem hd_integral_bound (N : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (A H : Mat k m) (ζ : E m) :
    ‖charFun (μ.map (PA A)) ζ + ∑ i ∈ Finset.Icc 1 N,
      hdCoeff N i * charFun (μ.map (PA (A + (i : ℝ) • H))) ζ‖ ≤
        ((Real.sqrt m * k * R) * ‖H‖ * ‖ζ‖) ^ N * (μ univ).toReal := by
  let g (i : ℕ) (x : Z k m) := hdCoeff N i * hdWave (A + (i : ℝ) • H) ζ x
  have hg : ∀ i ∈ Finset.Icc 1 N, Integrable (g i) μ :=
    fun i _ ↦ (hdWave_integrable μ (A + (i : ℝ) • H) ζ).const_mul (hdCoeff N i)
  have heq : (∫ x, hdWave A ζ x + ∑ i ∈ Finset.Icc 1 N, g i x ∂μ) =
      charFun (μ.map (PA A)) ζ + ∑ i ∈ Finset.Icc 1 N,
        hdCoeff N i * charFun (μ.map (PA (A + (i : ℝ) • H))) ζ := by
    rw [integral_add (hdWave_integrable μ A ζ) (integrable_finsetSum _ hg),
      integral_finsetSum _ hg, hdWave_integral]
    simp only [g, integral_const_mul, hdWave_integral]
  rw [← heq]
  apply norm_integral_le_of_norm_le_const
  have hball : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R := ae_iff.mpr hμ
  filter_upwards [hball] with x hx
  unfold g
  rw [hdWave_difference, norm_mul, norm_pow, hdWave, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdStep_bound hR H ζ x hx) N

private theorem hd_square_bound (s : Finset ℕ) (a : ℂ) (b c : ℕ → ℂ) {D U : ℝ}
    (hU : 0 ≤ U) (h : ‖a + ∑ i ∈ s, c i * b i‖ ^ 2 ≤ D * U) :
    ‖a‖ ^ 2 ≤ 2 * max (∑ i ∈ s, ‖c i‖ ^ 2) D * ((∑ i ∈ s, ‖b i‖ ^ 2) + U) := by
  have hs : ‖∑ i ∈ s, c i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖c i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖c i‖) (fun i ↦ ‖b i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_add_norm_add a
    (∑ i ∈ s, c i * b i)) 2).trans (add_sq_le.trans ?_)
  rw [mul_assoc 2 (max _ _), mul_add (max _ _), add_comm (_ * _) (_ * _)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hU)
  · exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- An order-`N` difference controls the unshifted Fourier value by the next `N`
projections and an error of order `2 * N` after squaring. -/
theorem high_difference {k m : ℕ} (N : ℕ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
    μ (Metric.closedBall 0 R)ᶜ = 0 → ∀ (A H : Mat k m) (ζ : E m),
    ‖charFun (μ.map (PA A)) ζ‖ ^ 2 ≤ C * ((∑ i ∈ Finset.Icc 1 N,
      ‖charFun (μ.map (PA (A + (i : ℝ) • H))) ζ‖ ^ 2) +
        (μ univ).toReal ^ 2 * ‖H‖ ^ (2 * N) * ‖ζ‖ ^ (2 * N)) := by
  let D := Real.sqrt m * k * R
  let S := ∑ i ∈ Finset.Icc 1 N, ‖hdCoeff N i‖ ^ 2
  have hS : 0 < S := by
    have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun i ↦ ‖hdCoeff N i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem)
    simp [hdCoeff, norm_pow]
  refine ⟨2 * max S (D ^ (2 * N)), by positivity, ?_⟩
  intro μ _ hμ A H ζ
  refine hd_square_bound (Finset.Icc 1 N) _ (fun i ↦
    charFun (μ.map (PA (A + (i : ℝ) • H))) ζ) (hdCoeff N) (by positivity) ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hd_integral_bound N hR.le μ hμ A H ζ) 2).trans_eq ?_
  dsimp [D]
  ring

end NullSections
