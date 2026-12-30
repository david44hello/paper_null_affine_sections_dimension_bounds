-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SingTransfer
public import NullSections.MatrixShift

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace BoxTransfer

/-! Matrix volume on a closed box has the required ball lower bound only
at centers in that box. Use the local estimate at almost every center of
the target law. -/

section Averaging
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma moment_le_of_le_add {a b e : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p)
    (h : a ≤ b + e) : a ^ p ≤ 2 ^ p * (b ^ p + e ^ p) := by
  have hmax : a ≤ 2 * max b e := by
    rw [two_mul]
    exact h.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow hmax hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.max_rpow hp]
  exact mul_le_mul_right (max_le le_self_add le_add_self) _

/-- Normalize by the actual mass of each neighborhood before using the lower bound.
This keeps the additive error independent of the ratio of the ball masses. -/
private lemma moment_le_of_local_bound {G : X → ℝ≥0∞} (hG : Measurable G)
    {s : Set X} {a K e V : ℝ≥0∞} (hV : 0 < V) (hs : V ≤ μ s)
    (h : ∀ y ∈ s, a ≤ K * (G y + e)) :
    a ≤ K * (V⁻¹ * (∫⁻ y in s, G y ∂μ) + e) := by
  have h0 := (hV.trans_le hs).ne'
  have hfin := measure_ne_top μ s
  have hav : a * μ s ≤ K * ((∫⁻ y in s, G y ∂μ) + e * μ s) := by
    have hge : Measurable (fun y ↦ G y + e) := hG.add measurable_const
    rw [← setLIntegral_const, ← setLIntegral_const s e, ← lintegral_add_left hG,
      ← lintegral_const_mul K hge]
    exact setLIntegral_mono (measurable_const.mul hge) h
  calc
    a = a * μ s * (μ s)⁻¹ := (ENNReal.mul_inv_cancel_right h0 hfin).symm
    _ ≤ K * ((∫⁻ y in s, G y ∂μ) + e * μ s) * (μ s)⁻¹ :=
      mul_le_mul_left hav _
    _ = K * ((μ s)⁻¹ * (∫⁻ y in s, G y ∂μ) + e) := by
      rw [mul_assoc, add_mul, ENNReal.mul_inv_cancel_right h0 hfin, mul_comm _ (μ s)⁻¹]
    _ ≤ _ := by gcongr

/-- Transfer using any symmetric measurable neighborhood relation. -/
theorem lintegral_rpow_le_of_symmetric_ae {B : X → Set X}
    (hB : MeasurableSet {z : X × X | z.2 ∈ B z.1})
    (hsym : ∀ x y, y ∈ B x ↔ x ∈ B y)
    {F : X → ℝ≥0∞} {p : ℝ} {V U E : ℝ≥0∞} (hp : 0 ≤ p) (hF : Measurable F)
    (hV : 0 < V) (hμ : ∀ᵐ x ∂ν, V ≤ μ (B x)) (hν : ∀ y, ν (B y) ≤ U)
    (hloc : ∀ x, ∀ y ∈ B x, F x ≤ F y + E) :
    (∫⁻ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫⁻ y, F y ^ p ∂μ) + E ^ p * ν univ) := by
  have hG : Measurable (fun x ↦ F x ^ p) := hF.pow_const p
  have hav : (∫⁻ x, ∫⁻ y in B x, F y ^ p ∂μ ∂ν) ≤ U * ∫⁻ y, F y ^ p ∂μ := by
    rw [lintegral_setLIntegral_eq_of_symmetric μ ν hB hsym hG, ← lintegral_const_mul U hG]
    exact lintegral_mono fun y ↦ mul_le_mul_left (hν y) _
  calc
    _ ≤ ∫⁻ x, 2 ^ p * (V⁻¹ * (∫⁻ y in B x, F y ^ p ∂μ) + E ^ p) ∂ν :=
      lintegral_mono_ae (hμ.mono fun x hx ↦ moment_le_of_local_bound hG hV hx
        fun y hy ↦ moment_le_of_le_add hp (hloc x y hy))
    _ = 2 ^ p * (V⁻¹ * (∫⁻ x, ∫⁻ y in B x, F y ^ p ∂μ ∂ν) + E ^ p * ν univ) := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp (by finiteness)),
        lintegral_add_right _ measurable_const, lintegral_const,
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV.ne')]
    _ ≤ _ := by
      rw [ENNReal.div_eq_inv_mul, mul_assoc V⁻¹]
      gcongr

end Averaging

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Closed-ball transfer for arbitrary nonnegative real exponents. -/
theorem lintegral_rpow_le_of_closedBall_ae {F : X → ℝ≥0∞} {p ρ : ℝ} {V U E : ℝ≥0∞}
    (hp : 0 ≤ p) (hF : Measurable F) (hV : 0 < V)
    (hμ : ∀ᵐ x ∂ν, V ≤ μ (Metric.closedBall x ρ)) (hν : ∀ y, ν (Metric.closedBall y ρ) ≤ U)
    (hloc : ∀ x, ∀ y ∈ Metric.closedBall x ρ, F x ≤ F y + E) :
    (∫⁻ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫⁻ y, F y ^ p ∂μ) + E ^ p * ν univ) :=
  lintegral_rpow_le_of_symmetric_ae (B := fun x ↦ Metric.closedBall x ρ)
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
    (fun _ _ ↦ Metric.mem_closedBall_comm) hp hF hV hμ hν hloc


open ProbabilityTheory

/-- Transfer on a family of fibers. The invariant input can be a single joint
moment, as in the flag estimate averaged over the outer plane `w`. -/
theorem lintegral_rpow_le_of_closedBall_ae_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ≥0∞} {p ρ : ℝ} {V U E : ℝ≥0∞} (hp : 0 ≤ p) (hF : Measurable F)
    (hV : 0 < V) (hα : ∀ᵐ w ∂ω, ∀ᵐ x ∂β w, V ≤ α w (Metric.closedBall x ρ))
    (hβ : ∀ᵐ w ∂ω, ∀ y, β w (Metric.closedBall y ρ) ≤ U)
    (hloc : ∀ᵐ w ∂ω, ∀ x, ∀ y ∈ Metric.closedBall x ρ, F (w, x) ≤ F (w, y) + E) :
    (∫⁻ z, F z ^ p ∂(ω ⊗ₘ β)) ≤
      2 ^ p * (U / V * (∫⁻ z, F z ^ p ∂(ω ⊗ₘ α)) + E ^ p * (ω ⊗ₘ β) univ) := by
  have hG : Measurable (fun z ↦ F z ^ p) := hF.pow_const p
  have hI : Measurable (fun w ↦ ∫⁻ x, F (w, x) ^ p ∂α w) :=
    hG.lintegral_kernel_prod_right'
  have hN : Measurable (fun w ↦ β w univ) := β.measurable_coe MeasurableSet.univ
  have hsum : Measurable (fun w ↦ U / V * (∫⁻ x, F (w, x) ^ p ∂α w) + E ^ p * β w univ) :=
    (measurable_const.mul hI).add (measurable_const.mul hN)
  rw [Measure.lintegral_compProd hG, Measure.lintegral_compProd hG,
    Measure.compProd_apply MeasurableSet.univ]
  simp only [preimage_univ]
  rw [← lintegral_const_mul _ hI, ← lintegral_const_mul _ hN,
    ← lintegral_add_left (measurable_const.fun_mul hI), ← lintegral_const_mul _ hsum]
  refine lintegral_mono_ae ?_
  filter_upwards [hα, hβ, hloc] with w hwα hwβ hw
  exact lintegral_rpow_le_of_closedBall_ae hp (hF.comp measurable_prodMk_left) hV hwα hwβ hw

-- Use the topology induced by the entrywise norm for the Haar lemmas.
private local instance matrixShiftBorel {k m : ℕ} :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

private local instance matrixShiftHaar {k m : ℕ} :
    @Measure.IsAddHaarMeasure (Mat k m)
      (inferInstance : NormedAddCommGroup (Mat k m)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume k m) :=
  matrixVolume_isAddHaarMeasure k m

theorem box_lower (q m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ U ∈ matBox q m 1,
      ENNReal.ofReal (c * r ^ ((m:ℝ)*q)) ≤ matrixLaw q m 1 (Metric.closedBall U r) := by
  obtain ⟨v,hv,hvol⟩ := matrixVolume_closedBall q m
  refine ⟨v / 2 ^ (m*q),by positivity,?_⟩
  intro r hr hr1 U hu
  have hnu : ‖U‖ ≤ 1 := (Matrix.norm_le_iff (by norm_num)).mpr hu
  let V := (1-r/2) • U
  have hvn : ‖V‖ ≤ 1-r/2 := by
    unfold V
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hnu
  have hd : dist V U ≤ r/2 := by
    rw [dist_eq_norm,show V-U = -(r/2) • U by unfold V; rw [sub_smul,one_smul,neg_smul]; abel,
      norm_smul,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hnu
  have hsub : Metric.closedBall V (r/2) ⊆ Metric.closedBall U r ∩ matBox q m 1 := by
    intro W hw
    have hd' := Metric.mem_closedBall.mp hw
    refine ⟨Metric.mem_closedBall.mpr (by linarith [dist_triangle W V U]),?_⟩
    change ∀ i j, ‖W i j‖ ≤ 1
    apply (Matrix.norm_le_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [← dist_zero_right] at hvn ⊢
    linarith [dist_triangle W V 0]
  rw [matrixLaw, Measure.restrict_apply measurableSet_closedBall]
  refine le_trans ?_ (measure_mono hsub)
  have he : matrixVolume q m (Metric.closedBall V (r/2)) =
      matrixVolume q m (Metric.closedBall 0 (r/2)) := by
    have hh : (fun x ↦ x + (-V)) ⁻¹' Metric.closedBall 0 (r/2) = Metric.closedBall V (r/2) := by
      ext x
      simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
    rw [← hh,measure_preimage_add_right]
  rw [he,hvol _ (by positivity),← Nat.cast_mul,Real.rpow_natCast,div_pow]
  exact le_of_eq (by congr 1; ring)

end BoxTransfer

end NullSections
