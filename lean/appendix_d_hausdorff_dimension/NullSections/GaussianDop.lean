-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Energies
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

private theorem dop_matrixLaw (k m : ℕ) (B : ℝ) :
    matrixLaw k m B = (volume : Measure (Mat k m)).restrict (KPlane.box k m B) := by
  have hv : matrixVolume k m = (volume : Measure (Mat k m)) := by
    ext S hS
    have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
      continuous_id.matrixOf.measurable
    rw [matrixVolume, Measure.map_apply hm hS]
    rfl
  rw [matrixLaw, hv]
  rfl

theorem dop_measurable_SE (μ : Measure (Z k m)) [IsFiniteMeasure μ] (M : ℕ) (t : ℝ) :
    Measurable (fun A : Mat k m ↦ KPlane.SE M t (μ.map (PA A))) := by
  have hφ : Measurable (fun p : Mat k m × E m ↦ charFun (μ.map (PA p.1)) p.2) := by
    have hPA : Continuous (fun p : (Mat k m × E m) × Z k m ↦ PA p.1.1 p.2) :=
      continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hc : Continuous (fun p : (Mat k m × E m) × Z k m ↦
        Complex.exp (((inner ℝ (PA p.1.1 p.2) p.1.2 : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    have heq : (fun p : Mat k m × E m ↦ charFun (μ.map (PA p.1)) p.2) =
        fun p ↦ ∫ z, Complex.exp (((inner ℝ (PA p.1 z) p.2 : ℝ) : ℂ) * Complex.I) ∂μ := by
      funext p
      have hm : Measurable (PA p.1) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      have he : Continuous (fun x : E m ↦
          Complex.exp (((inner ℝ x p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
      rw [charFun_apply, integral_map hm.aemeasurable he.aestronglyMeasurable]
    rw [heq]
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hf : Measurable (fun p : Mat k m × E m ↦
      ‖charFun (μ.map (PA p.1)) p.2‖ ^ 2 * (t ^ 2 * ‖p.2‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖p.2‖ ^ 2) / 2)) := by
    exact ((hφ.norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Cauchy–Schwarz preserves a common mass factor, even when that mass is zero. -/
theorem dop_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {D U V : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) {W : ℝ≥0∞}
    (hF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal U * W)
    (hG : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal V * W) :
    ∫⁻ x, ENNReal.ofReal (D * √(f x) * √(g x)) ∂μ ≤ ENNReal.ofReal (D * √(U * V)) * W := by
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  have hpp : p + p = 1 := by norm_num [p]
  have hs (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal √x = ENNReal.ofReal x ^ p := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx hp]
  calc
    _ = ∫⁻ x, ENNReal.ofReal D *
          (ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (g x) ^ p) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        hs _ (hf₀ x), hs _ (hg₀ x)]
    _ ≤ ENNReal.ofReal D * ((ENNReal.ofReal U * W) ^ p * (ENNReal.ofReal V * W) ^ p) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((ENNReal.lintegral_mul_norm_pow_le
        hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable hp hp hpp).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hF hp) (ENNReal.rpow_le_rpow hG hp))) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hD, hs _ (mul_nonneg hU hV), ENNReal.ofReal_mul hU,
        ENNReal.mul_rpow_of_nonneg _ W hp, ENNReal.mul_rpow_of_nonneg _ W hp,
        ENNReal.mul_rpow_of_nonneg _ _ hp, mul_mul_mul_comm _ (W ^ p),
        ← ENNReal.rpow_add_of_nonneg _ _ hp hp, hpp, ENNReal.rpow_one,
        mul_assoc (ENNReal.ofReal D) _ W]

/-- Use the total mass of the averaged source in the Gaussian ball estimate. -/
theorem volume_source (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hb : 0 < B) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ Q : Chart k m,
      ∀ t X : ℝ, 0 < t → 0 ≤ X →
      (∀ x, Q.avg (Metric.closedBall x t) ≤ ENNReal.ofReal X) →
      (∫⁻ A, ENNReal.ofReal (KPlane.SE (k+m) t (Q.avg.map (PA A))) ∂matrixLaw k m B) ≤
        ENNReal.ofReal (S * t ^ (-(m : ℝ)) * X) * Q.mass := by
  obtain ⟨C, c, hC, hc, hSE⟩ :=
    KPlane.lintegral_SE_le hk hm (k+m) (by omega) B hb
  let Z₀ := KPlane.shellConst c (k + m) *
    (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m)
  have hZ₀ : 0 ≤ Z₀ :=
    mul_nonneg (KPlane.shellConst_nonneg hc _) (by positivity)
  refine ⟨C * Z₀, mul_nonneg hC hZ₀, ?_⟩
  intro Q t X ht hX hball
  have hmass := ENNReal.ofReal_toReal (measure_ne_top Q.avg univ)
  have hZ : KPlane.gZ c t Q.avg ≤ Z₀ * (Q.avg univ).toReal * X :=
    KPlane.gZ_le_of_ball hc ht ENNReal.toReal_nonneg hX Q.avg hmass.ge hball
  rw [dop_matrixLaw]
  refine (hSE Q.avg t ht).trans ?_
  rw [Q.mass_eq, ← hmass, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hZ
    (show 0 ≤ C * t ^ (-(m : ℝ)) by positivity)).trans_eq (by ring)

/-- The output estimate is pointwise in the direction and uses its own kernel mass. -/
theorem dop_output (k m : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (Q : Chart k m) (t Y : ℝ), 0 < t → 0 ≤ Y →
      (∀ A u, Q.out A (Metric.closedBall u t) ≤ ENNReal.ofReal Y) →
      ∀ A, t ^ (-(m : ℝ)) * KPlane.gE t (Q.out A) (Q.out A) ≤
        T * t ^ (-(m : ℝ)) * Y * (Q.σ A univ).toReal := by
  let T := KPlane.shellConst (1 / 2) m * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m
  refine ⟨T, mul_nonneg (KPlane.shellConst_nonneg (by norm_num) _) (by positivity), ?_⟩
  intro Q t Y ht hY hball A
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hmass : Q.out A univ ≤ ENNReal.ofReal (Q.σ A univ).toReal := by
    change (Q.σ A).map (PA A) univ ≤ _
    rw [Measure.map_apply hPA MeasurableSet.univ, preimage_univ,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hE : KPlane.gE t (Q.out A) (Q.out A) ≤ T * (Q.σ A univ).toReal * Y :=
    KPlane.gE_le_of_ball ht ENNReal.toReal_nonneg hY (Q.out A) hmass (hball A)
  exact (mul_le_mul_of_nonneg_left hE
    (Real.rpow_nonneg ht.le (-(m : ℝ)))).trans_eq (by ring)

private theorem dop_scale {D S T v X Y : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hv : 0 ≤ v) :
    D * √(S * v * X * (T * v * Y)) ≤ (D * √(S * T) + 1) * v * √(X * Y) := by
  rw [show S * v * X * (T * v * Y) = S * T * (v ^ 2 * (X * Y)) by ring,
    Real.sqrt_mul (mul_nonneg hS hT), Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hv) (Real.sqrt_nonneg _)

/-- Averaging the Gaussian finite difference retains the full mass of the chart. -/
theorem integrated_dop {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m), Q.ξ = matrixLaw k m B → ∀ (n : ℕ) (X Y : ℝ),
      0 ≤ X → 0 ≤ Y →
      (∀ x, Q.avg (Metric.closedBall x (side n)) ≤ ENNReal.ofReal X) →
      (∀ A u, Q.out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal Y) →
      (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m)
        (fun l ↦ KPlane.J (side l) (Q.avg.map (PA A)) (Q.out A)) n| ∂Q.ξ) ≤
        ENNReal.ofReal (C * side n ^ (-(m : ℝ)) * Real.sqrt (X * Y)) * Q.mass := by
  obtain ⟨D, hD, hdop⟩ := KPlane.dop_J_le m (k+m)
  obtain ⟨S, hS, hsource⟩ := volume_source hk hm hb
  obtain ⟨T, hT, houtput⟩ := dop_output k m
  refine ⟨D * √(S * T) + 1, by positivity, ?_⟩
  intro Q hξ n X Y hX hY hx hy
  have ht := side_pos n
  let v := side n ^ (-(m : ℝ))
  have hv : 0 ≤ v := Real.rpow_nonneg ht.le _
  let f := fun A ↦ KPlane.SE (k+m) (side n) (Q.avg.map (PA A))
  let g := fun A ↦ T * v * Y * (Q.σ A univ).toReal
  have hf : Measurable f := dop_measurable_SE Q.avg (k+m) (side n)
  have hg : Measurable g :=
    measurable_const.mul (Q.σ.measurable_coe MeasurableSet.univ).ennreal_toReal
  have hf₀ : ∀ A, 0 ≤ f A := fun A ↦ KPlane.SE_nonneg _ _ _
  have hg₀ : ∀ A, 0 ≤ g A := by intro A; unfold g; positivity
  have hF : ∫⁻ A, ENNReal.ofReal (f A) ∂Q.ξ ≤ ENNReal.ofReal (S * v * X) * Q.mass :=
    by rw [hξ]; exact hsource Q _ X ht hX hx
  have hG : ∫⁻ A, ENNReal.ofReal (g A) ∂Q.ξ ≤ ENNReal.ofReal (T * v * Y) * Q.mass := by
    rw [Q.mass_eq, Q.avg_apply MeasurableSet.univ,
      ← lintegral_const_mul _ (Q.σ.measurable_coe MeasurableSet.univ)]
    exact le_of_eq (lintegral_congr fun A ↦ by
      unfold g
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)])
  calc
    _ ≤ ∫⁻ A, ENNReal.ofReal (D * √(f A) * √(g A)) ∂Q.ξ := by
      refine lintegral_mono fun A ↦ ENNReal.ofReal_le_ofReal ?_
      have : IsFiniteMeasure (Q.out A) := by
        change IsFiniteMeasure ((Q.σ A).map (PA A))
        infer_instance
      have h := hdop (Q.avg.map (PA A)) (Q.out A) n
      have hside (l : ℕ) : (2 : ℝ)⁻¹ ^ l = side l := by
        rw [side, zpow_neg, zpow_natCast, inv_pow]
      simp only [hside] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (houtput Q _ Y ht hY hy A)) (by positivity))
    _ ≤ ENNReal.ofReal (D * √(S * v * X * (T * v * Y))) * Q.mass :=
      dop_cauchy hf hg hf₀ hg₀ hD (by positivity) (by positivity) hF hG
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (dop_scale hS hT hv)) _

end NullSections
