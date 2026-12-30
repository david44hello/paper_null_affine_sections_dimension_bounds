-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Transfer of a moment from invariant to singular directions

The single-space estimate is `lintegral_rpow_le_of_closedBall`. For an outer
plane parameter and a common model for the fibers, use `singular_moment_transfer_kernel`
or `singular_first_moment_decay_kernel`. The only geometric inputs are the two
ball bounds and control of the variation of the function on a ball.
-/

section Averaging

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Tonelli for a symmetric measurable family of neighborhoods. -/
theorem lintegral_setLIntegral_eq_of_symmetric (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B : X → Set X}
    (hB : MeasurableSet {z : X × X | z.2 ∈ B z.1})
    (hsym : ∀ x y, y ∈ B x ↔ x ∈ B y) {G : X → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, ∫⁻ y in B x, G y ∂μ ∂ν) = ∫⁻ y, ν (B y) * G y ∂μ := by
  have hmeas (x : X) : MeasurableSet (B x) := measurable_prodMk_left hB
  have hjoint : Measurable (Function.uncurry (fun x y ↦ (B x).indicator G y)) :=
    (hG.comp measurable_snd).indicator hB
  calc
    _ = ∫⁻ x, ∫⁻ y, (B x).indicator G y ∂μ ∂ν := by
      simp_rw [lintegral_indicator (hmeas _)]
    _ = ∫⁻ y, ∫⁻ x, (B x).indicator G y ∂ν ∂μ :=
      lintegral_lintegral_swap hjoint.aemeasurable
    _ = _ := by
      refine lintegral_congr fun y ↦ ?_
      have heq : (fun x ↦ (B x).indicator G y) = (B y).indicator (fun _ ↦ G y) := by
        funext x
        by_cases hy : y ∈ B x
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hsym x y).mp hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hsym x y).mpr hy)]
      rw [heq, lintegral_indicator (hmeas y), setLIntegral_const, mul_comm]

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
theorem lintegral_rpow_le_of_symmetric {B : X → Set X}
    (hB : MeasurableSet {z : X × X | z.2 ∈ B z.1})
    (hsym : ∀ x y, y ∈ B x ↔ x ∈ B y)
    {F : X → ℝ≥0∞} {p : ℝ} {V U E : ℝ≥0∞} (hp : 0 ≤ p) (hF : Measurable F)
    (hV : 0 < V) (hμ : ∀ x, V ≤ μ (B x)) (hν : ∀ y, ν (B y) ≤ U)
    (hloc : ∀ x, ∀ y ∈ B x, F x ≤ F y + E) :
    (∫⁻ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫⁻ y, F y ^ p ∂μ) + E ^ p * ν univ) := by
  have hG : Measurable (fun x ↦ F x ^ p) := hF.pow_const p
  have hav : (∫⁻ x, ∫⁻ y in B x, F y ^ p ∂μ ∂ν) ≤ U * ∫⁻ y, F y ^ p ∂μ := by
    rw [lintegral_setLIntegral_eq_of_symmetric μ ν hB hsym hG, ← lintegral_const_mul U hG]
    exact lintegral_mono fun y ↦ mul_le_mul_left (hν y) _
  calc
    _ ≤ ∫⁻ x, 2 ^ p * (V⁻¹ * (∫⁻ y in B x, F y ^ p ∂μ) + E ^ p) ∂ν :=
      lintegral_mono fun x ↦ moment_le_of_local_bound hG hV (hμ x)
        fun y hy ↦ moment_le_of_le_add hp (hloc x y hy)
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
theorem lintegral_rpow_le_of_closedBall {F : X → ℝ≥0∞} {p ρ : ℝ} {V U E : ℝ≥0∞}
    (hp : 0 ≤ p) (hF : Measurable F) (hV : 0 < V)
    (hμ : ∀ x, V ≤ μ (Metric.closedBall x ρ)) (hν : ∀ y, ν (Metric.closedBall y ρ) ≤ U)
    (hloc : ∀ x, ∀ y ∈ Metric.closedBall x ρ, F x ≤ F y + E) :
    (∫⁻ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫⁻ y, F y ^ p ∂μ) + E ^ p * ν univ) :=
  lintegral_rpow_le_of_symmetric (B := fun x ↦ Metric.closedBall x ρ)
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
    (fun _ _ ↦ Metric.mem_closedBall_comm) hp hF hV hμ hν hloc

/-- Open-ball variant of the moment transfer. -/
theorem lintegral_rpow_le_of_ball {F : X → ℝ≥0∞} {p ρ : ℝ} {V U E : ℝ≥0∞}
    (hp : 0 ≤ p) (hF : Measurable F) (hV : 0 < V)
    (hμ : ∀ x, V ≤ μ (Metric.ball x ρ)) (hν : ∀ y, ν (Metric.ball y ρ) ≤ U)
    (hloc : ∀ x, ∀ y ∈ Metric.ball x ρ, F x ≤ F y + E) :
    (∫⁻ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫⁻ y, F y ^ p ∂μ) + E ^ p * ν univ) :=
  lintegral_rpow_le_of_symmetric (B := fun x ↦ Metric.ball x ρ)
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    (fun _ _ ↦ Metric.mem_ball_comm) hp hF hV hμ hν hloc

open ProbabilityTheory

/-- Transfer on a family of fibers. The invariant input can be a single joint
moment, as in the flag estimate averaged over the outer plane `w`. -/
theorem lintegral_rpow_le_of_closedBall_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ≥0∞} {p ρ : ℝ} {V U E : ℝ≥0∞} (hp : 0 ≤ p) (hF : Measurable F)
    (hV : 0 < V) (hα : ∀ᵐ w ∂ω, ∀ x, V ≤ α w (Metric.closedBall x ρ))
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
  exact lintegral_rpow_le_of_closedBall hp (hF.comp measurable_prodMk_left) hV hwα hwβ hw

/-! ### Real moments at a fixed scale -/

private theorem real_moment_of_lintegral_transfer {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} [IsFiniteMeasure ν] {F : Y → ℝ} {p V U E : ℝ}
    (hp : 0 ≤ p) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hV : 0 < V) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hint : Integrable (fun x ↦ F x ^ p) μ)
    (h : (∫⁻ x, ENNReal.ofReal (F x) ^ p ∂ν) ≤ 2 ^ p *
      (ENNReal.ofReal U / ENNReal.ofReal V * (∫⁻ y, ENNReal.ofReal (F y) ^ p ∂μ) +
       ENNReal.ofReal E ^ p * ν univ)) :
    Integrable (fun x ↦ F x ^ p) ν ∧
    (∫ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫ y, F y ^ p ∂μ) + E ^ p * (ν univ).toReal) := by
  have hpow (x : Y) : 0 ≤ F x ^ p := Real.rpow_nonneg (hF0 x) _
  have hI : 0 ≤ ∫ y, F y ^ p ∂μ := integral_nonneg hpow
  have hbound : (∫⁻ x, ENNReal.ofReal (F x ^ p) ∂ν) ≤
      ENNReal.ofReal (2 ^ p * (U / V * (∫ y, F y ^ p ∂μ) + E ^ p * (ν univ).toReal)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hV,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpow),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hE hp,
      ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (hF0 _) hp]
    exact h
  have hνint : Integrable (fun x ↦ F x ^ p) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hF.pow_const p).aestronglyMeasurable
      (ae_of_all _ hpow)).mp (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hνint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hνint (ae_of_all _ hpow)]

/-- The bound also proves integrability on the singular side. Only the invariant
moment has to be known integrable in advance. -/
theorem integral_rpow_le_of_closedBall {F : X → ℝ} {p ρ V U E : ℝ}
    (hp : 0 ≤ p) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hV : 0 < V) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hμ : ∀ x, ENNReal.ofReal V ≤ μ (Metric.closedBall x ρ))
    (hν : ∀ y, ν (Metric.closedBall y ρ) ≤ ENNReal.ofReal U)
    (hloc : ∀ x, ∀ y ∈ Metric.closedBall x ρ, F x ≤ F y + E)
    (hint : Integrable (fun x ↦ F x ^ p) μ) :
    Integrable (fun x ↦ F x ^ p) ν ∧
    (∫ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫ y, F y ^ p ∂μ) + E ^ p * (ν univ).toReal) := by
  refine real_moment_of_lintegral_transfer hp hF hF0 hV hU hE hint ?_
  exact lintegral_rpow_le_of_closedBall hp hF.ennreal_ofReal (ENNReal.ofReal_pos.mpr hV)
    hμ hν fun x y hy ↦ (ENNReal.ofReal_le_ofReal (hloc x y hy)).trans ENNReal.ofReal_add_le

private lemma singular_scale_factors (p lam d θ c : ℝ) {t C M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C * t ^ ((1 + lam) * (d - θ)) / (c * t ^ ((1 + lam) * d)) =
      C / c * t ^ (-((1 + lam) * θ)) ∧
    (C * M * t ^ lam) ^ p = (C * M) ^ p * t ^ (p * lam) := by
  constructor
  · rw [mul_div_mul_comm, ← Real.rpow_sub ht]
    ring_nf
  · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le, mul_comm lam p]

/-- At radius `t ^ (1 + lam)` the dimension `d` cancels in the ball-mass ratio.
The invariant moment loses a factor `t ^ (-((1 + lam) * θ))` and the rotation
error contributes a power `t ^ (p * lam)`. -/
theorem singular_moment_transfer {F : X → ℝ} {p t lam d θ c C M : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hμ : ∀ x, ENNReal.ofReal (c * t ^ ((1 + lam) * d)) ≤
      μ (Metric.closedBall x (t ^ (1 + lam))))
    (hν : ∀ y, ν (Metric.closedBall y (t ^ (1 + lam))) ≤
      ENNReal.ofReal (C * t ^ ((1 + lam) * (d - θ))))
    (hloc : ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)), F x ≤ F y + C * M * t ^ lam)
    (hint : Integrable (fun x ↦ F x ^ p) μ) :
    Integrable (fun x ↦ F x ^ p) ν ∧
    (∫ x, F x ^ p ∂ν) ≤ 2 ^ p * (C / c * t ^ (-((1 + lam) * θ)) * (∫ y, F y ^ p ∂μ) +
      (C * M) ^ p * t ^ (p * lam) * (ν univ).toReal) := by
  obtain ⟨hratio, herr⟩ := singular_scale_factors p lam d θ c ht hC hM
  rw [← hratio, ← herr]
  exact integral_rpow_le_of_closedBall hp hF hF0 (by positivity) (by positivity)
    (by positivity) hμ hν hloc hint

/-- Joint version of `singular_moment_transfer` for the flag estimate. Both
direction laws can vary with `w`. Ball and rotation bounds are needed only
almost everywhere in the outer variable. -/
theorem singular_moment_transfer_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ} {p t lam d θ c C M : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hα : ∀ᵐ w ∂ω, ∀ x, ENNReal.ofReal (c * t ^ ((1 + lam) * d)) ≤
      α w (Metric.closedBall x (t ^ (1 + lam))))
    (hβ : ∀ᵐ w ∂ω, ∀ y, β w (Metric.closedBall y (t ^ (1 + lam))) ≤
      ENNReal.ofReal (C * t ^ ((1 + lam) * (d - θ))))
    (hloc : ∀ᵐ w ∂ω, ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)),
      F (w, x) ≤ F (w, y) + C * M * t ^ lam)
    (hint : Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ α)) :
    Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ β) ∧
    (∫ z, F z ^ p ∂(ω ⊗ₘ β)) ≤ 2 ^ p *
      (C / c * t ^ (-((1 + lam) * θ)) * (∫ z, F z ^ p ∂(ω ⊗ₘ α)) +
        (C * M) ^ p * t ^ (p * lam) * ((ω ⊗ₘ β) univ).toReal) := by
  obtain ⟨hratio, herr⟩ := singular_scale_factors p lam d θ c ht hC hM
  rw [← hratio, ← herr]
  refine real_moment_of_lintegral_transfer hp hF hF0 (by positivity) (by positivity)
    (by positivity) hint ?_
  refine lintegral_rpow_le_of_closedBall_kernel hp hF.ennreal_ofReal (by positivity) hα hβ ?_
  filter_upwards [hloc] with w hw
  exact fun x y hy ↦ (ENNReal.ofReal_le_ofReal (hw x y hy)).trans ENNReal.ofReal_add_le

/-! ### Exponents after inserting the invariant moment estimate

Here `I`, `J` and `N` are the invariant moment, singular moment and singular mass.
The scalar form also applies when all three have been integrated over an outer parameter.
-/

/-- The first-moment exponent for the fine bands, with `lam` the extra power
in the averaging radius. -/
def singularKappa (s p ε lam θ : ℝ) : ℝ := min ((s - p - ε - (1 + lam) * θ) / p) lam

theorem singularKappa_pos {s p ε lam θ : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hgap : 0 < s - p - ε - (1 + lam) * θ) : 0 < singularKappa s p ε lam θ :=
  lt_min (div_pos hgap hp) hlam

/-- Keep both powers of `t` and the original `M ^ (p - 2)` explicit. -/
theorem singular_moment_exponents {s p ε lam θ t c C A M I J N : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C)
    (hI : I ≤ A * M ^ (p - 2) * t ^ (s - p - ε))
    (hJ : J ≤ 2 ^ p * (C / c * t ^ (-((1 + lam) * θ)) * I +
      (C * M) ^ p * t ^ (p * lam) * N)) :
    J ≤ 2 ^ p * (C / c * A * M ^ (p - 2) * t ^ (s - p - ε - (1 + lam) * θ) +
      (C * M) ^ p * t ^ (p * lam) * N) := by
  refine hJ.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg (s - p - ε), Real.rpow_add ht]
  ring

/-- For `M ≥ 1` the invariant moment factor is bounded by `M ^ p`.
The resulting bound is a constant times `(M * t ^ κ) ^ p`. -/
theorem singular_moment_le_kappa {s p ε lam θ t c C A M I J N : ℝ}
    (hp : 0 < p) (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M) (hN : 0 ≤ N)
    (hI : I ≤ A * M ^ (p - 2) * t ^ (s - p - ε))
    (hJ : J ≤ 2 ^ p * (C / c * t ^ (-((1 + lam) * θ)) * I +
      (C * M) ^ p * t ^ (p * lam) * N)) :
    J ≤ 2 ^ p * (C / c * A + C ^ p * N) * (M * t ^ singularKappa s p ε lam θ) ^ p := by
  let κ := singularKappa s p ε lam θ
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMpow : M ^ (p - 2) ≤ M ^ p :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hκ : κ * p ≤ s - p - ε - (1 + lam) * θ :=
    (le_div_iff₀ hp).mp (min_le_left _ _)
  have hκ' : κ * p ≤ p * lam := by
    rw [mul_comm p lam]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
  have htκ := Real.rpow_le_rpow_of_exponent_ge ht ht1 hκ
  have htκ' := Real.rpow_le_rpow_of_exponent_ge ht ht1 hκ'
  calc
    J ≤ _ := singular_moment_exponents ht hc hC hI hJ
    _ ≤ 2 ^ p * (C / c * A * M ^ p * t ^ (κ * p) +
        (C * M) ^ p * t ^ (κ * p) * N) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hC hM0, Real.mul_rpow hM0 (by positivity), ← Real.rpow_mul ht.le]
      dsimp [κ]
      ring

/-! ### From the singular moment to the integrated supremum -/

/-- Hölder with the mass factor displayed, including the endpoint `p = 1`. -/
theorem integral_le_of_rpow_moment {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} [IsFiniteMeasure ξ] {F : Y → ℝ} {p K R : ℝ}
    (hp : 1 ≤ p) (hK : 0 ≤ K) (hR : 0 ≤ R) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hint : Integrable (fun x ↦ F x ^ p) ξ) (hmoment : (∫ x, F x ^ p ∂ξ) ≤ K * R ^ p) :
    Integrable F ξ ∧ (∫ x, F x ∂ξ) ≤ K ^ (1 / p) * (ξ univ).toReal ^ (1 - 1 / p) * R := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using And.intro hint hmoment
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hLp : MemLp F (ENNReal.ofReal p) ξ := by
    rw [← integrable_norm_rpow_iff hF.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_of_nonneg (hF0 _)] using hint
  refine ⟨hLp.integrable (ENNReal.one_le_ofReal.mpr hp.le), ?_⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq : 1 / Real.conjExponent p = 1 - 1 / p := by
    simp only [one_div]
    linarith [(Real.holderConjugate_iff.mp hpq).2]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all ξ hF0)
    (ae_of_all ξ fun _ ↦ zero_le_one) hLp (memLp_const (1 : ℝ))
  calc
    _ ≤ (∫ x, F x ^ p ∂ξ) ^ (1 / p) * (ξ univ).toReal ^ (1 - 1 / p) := by
      simpa [hq, Measure.real] using hh
    _ ≤ (K * R ^ p) ^ (1 / p) * (ξ univ).toReal ^ (1 - 1 / p) := by
      have h0 : 0 ≤ ∫ x, F x ^ p ∂ξ := integral_nonneg fun x ↦ Real.rpow_nonneg (hF0 x) _
      gcongr
    _ = _ := by
      rw [Real.mul_rpow hK (by positivity), one_div, Real.rpow_rpow_inv hR hp0.ne']
      ring

/-- Apply the rotation estimate on the averaging ball of radius `t ^ (1 + lam)`. -/
theorem singular_local_bound_of_rotation {Y : Type*} [PseudoMetricSpace Y]
    {F : Y → ℝ} {C M t : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hrot : ∀ x y, |F x - F y| ≤ C * M / t * dist x y) (lam : ℝ) :
    ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)), F x ≤ F y + C * M * t ^ lam := by
  intro x y hy
  rw [Metric.mem_closedBall', Real.rpow_add ht, Real.rpow_one] at hy
  rw [add_comm, ← sub_le_iff_le_add]
  calc
    F x - F y ≤ |F x - F y| := le_abs_self _
    _ ≤ C * M / t * dist x y := hrot x y
    _ ≤ C * M / t * (t * t ^ lam) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']

/-- Fine-band estimate from the rotation bound, ball bounds and invariant moment.
The loss in the ball exponent is `θ`. The mass factor allows an arbitrary finite
singular measure, including a restriction to a piece. -/
theorem singular_first_moment_decay {F : X → ℝ} {s p ε lam θ t d c C A M : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hgap : 0 < s - p - ε - (1 + lam) * θ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hF0 : ∀ x, 0 ≤ F x) (hrot : ∀ x y, |F x - F y| ≤ C * M / t * dist x y)
    (hμ : ∀ x, ENNReal.ofReal (c * (t ^ (1 + lam)) ^ d) ≤
      μ (Metric.closedBall x (t ^ (1 + lam))))
    (hν : BallBoundAt ν (d - θ) C (t ^ (1 + lam)))
    (hint : Integrable (fun x ↦ F x ^ p) μ)
    (hmoment : (∫ x, F x ^ p ∂μ) ≤ A * M ^ (p - 2) * t ^ (s - p - ε)) :
    0 < singularKappa s p ε lam θ ∧ Integrable F ν ∧
    (∫ x, F x ∂ν) ≤ (2 ^ p * (C / c * A + C ^ p * (ν univ).toReal)) ^ (1 / p) *
      (ν univ).toReal ^ (1 - 1 / p) * (M * t ^ singularKappa s p ε lam θ) := by
  have hp0 := zero_lt_one.trans_le hp
  have hM0 := zero_le_one.trans hM
  have hLip : LipschitzWith ⟨C * M / t, by positivity⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.dist_eq]; exact hrot x y
  have hF := hLip.continuous.measurable
  unfold BallBoundAt at hν
  simp_rw [← Real.rpow_mul ht.le] at hμ hν
  obtain ⟨hνint, htransfer⟩ := singular_moment_transfer hp0.le ht hc hC hM0 hF hF0 hμ hν
    (singular_local_bound_of_rotation ht hC hM0 hrot lam) hint
  have hdecay := singular_moment_le_kappa hp0 ht ht1 hc hC hA hM ENNReal.toReal_nonneg
    hmoment htransfer
  exact ⟨singularKappa_pos hp0 hlam hgap,
    integral_le_of_rpow_moment hp (by positivity) (by positivity) hF hF0 hνint hdecay⟩

/-- Fine-band decay for the joint law of the flags. Only the joint invariant
moment is assumed to satisfy the power bound. -/
theorem singular_first_moment_decay_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ} {s p ε lam θ t d c C A M : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hgap : 0 < s - p - ε - (1 + lam) * θ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hrot : ∀ᵐ w ∂ω, ∀ x y, |F (w, x) - F (w, y)| ≤ C * M / t * dist x y)
    (hα : ∀ᵐ w ∂ω, ∀ x, ENNReal.ofReal (c * (t ^ (1 + lam)) ^ d) ≤
      α w (Metric.closedBall x (t ^ (1 + lam))))
    (hβ : ∀ᵐ w ∂ω, BallBoundAt (β w) (d - θ) C (t ^ (1 + lam)))
    (hint : Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ α))
    (hmoment : (∫ z, F z ^ p ∂(ω ⊗ₘ α)) ≤ A * M ^ (p - 2) * t ^ (s - p - ε)) :
    0 < singularKappa s p ε lam θ ∧ Integrable F (ω ⊗ₘ β) ∧
    (∫ z, F z ∂(ω ⊗ₘ β)) ≤
      (2 ^ p * (C / c * A + C ^ p * ((ω ⊗ₘ β) univ).toReal)) ^ (1 / p) *
      ((ω ⊗ₘ β) univ).toReal ^ (1 - 1 / p) * (M * t ^ singularKappa s p ε lam θ) := by
  have hp0 := zero_lt_one.trans_le hp
  have hM0 := zero_le_one.trans hM
  unfold BallBoundAt at hβ
  simp_rw [← Real.rpow_mul ht.le] at hα hβ
  have hloc : ∀ᵐ w ∂ω, ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)),
      F (w, x) ≤ F (w, y) + C * M * t ^ lam := by
    filter_upwards [hrot] with w hw
    exact singular_local_bound_of_rotation (F := fun x ↦ F (w, x)) ht hC hM0 hw lam
  obtain ⟨hβint, htransfer⟩ :=
    singular_moment_transfer_kernel hp0.le ht hc hC hM0 hF hF0 hα hβ hloc hint
  have hdecay := singular_moment_le_kappa hp0 ht ht1 hc hC hA hM ENNReal.toReal_nonneg
    hmoment htransfer
  exact ⟨singularKappa_pos hp0 hlam hgap,
    integral_le_of_rpow_moment hp (by positivity) (by positivity) hF hF0 hβint hdecay⟩

end NullSections
