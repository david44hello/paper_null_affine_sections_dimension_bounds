-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Positive cell comparison with the original individual mass -/

/-- Existence of an even smooth compactly supported probability density `ψ` on `ℝᵐ` bounded
below by a positive constant `c₀ > 0` on `closedBall 0 R`. -/
theorem exists_even_smoothProbDensity_pos_on_ball (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ (ψ : E m → ℝ) (c₀ : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧
      0 < c₀ ∧ ∀ v ∈ Metric.closedBall (0 : E m) R, c₀ ≤ ψ v := by
  let f : ContDiffBump (0 : E m) := ⟨R, R + 1, hR, by linarith⟩
  let g : E m → ℝ := fun v ↦ (1 / 2 : ℝ) * (f v + f (-v))
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul (f.contDiff.add (f.contDiff.comp contDiff_neg))
  have hg_supp : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun v ↦ f (-v)) :=
      f.hasCompactSupport.comp_homeomorph (Homeomorph.neg (E m))
    exact (f.hasCompactSupport.add h1).mul_left
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by
    dsimp only [g]; linarith [f.nonneg (x := v), f.nonneg (x := -v)]
  have hg_one : ∀ v ∈ Metric.closedBall (0 : E m) R, g v = 1 := by
    intro v hv
    have hv' : -v ∈ Metric.closedBall (0 : E m) R := by simpa [Metric.mem_closedBall] using hv
    have h1 : f v = 1 := f.one_of_mem_closedBall hv
    have h2 : f (-v) = 1 := f.one_of_mem_closedBall hv'
    dsimp only [g]; linarith
  have hg_int_pos : 0 < ∫ v : E m, g v := by
    have hcont : Continuous g := hg_cont.continuous
    have hint : Integrable g := hcont.integrable_of_hasCompactSupport hg_supp
    have hg0 : 0 < g 0 := by
      have : g 0 = 1 := hg_one 0 (Metric.mem_closedBall_self hR.le)
      linarith
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hg_nn (ne_of_gt hg0)
  let c₀ : ℝ := (∫ v : E m, g v)⁻¹
  let ψ : E m → ℝ := fun v ↦ c₀ * g v
  refine ⟨ψ, c₀, ⟨?_, ?_, ?_, ?_⟩, ?_, inv_pos.mpr hg_int_pos, ?_⟩
  · exact contDiff_const.mul hg_cont
  · exact hg_supp.mul_left
  · intro v; exact mul_nonneg (inv_nonneg.mpr hg_int_pos.le) (hg_nn v)
  · simp only [ψ, integral_const_mul, c₀]
    exact inv_mul_cancel₀ hg_int_pos.ne'
  · intro v; simp only [ψ, g, neg_neg, add_comm]
  · intro v hv; simp only [ψ, hg_one v hv, mul_one, le_refl]

/-- Radius on which the comparison density needs a uniform positive lower bound. -/
def chargeRadius (k m : ℕ) (B : ℝ) : ℝ :=
  (1 + B * (k : ℝ) * Real.sqrt m) * Real.sqrt (max k m) + Real.sqrt m + 1

private theorem charge_PA_lipschitz {k m : ℕ} {B_chart : ℝ} (hB : 0 < B_chart) :
    ∀ A ∈ matBox k m B_chart, ∀ x y : Z k m,
      ‖PA A x - PA A y‖ ≤ (1 + B_chart * (k : ℝ) * Real.sqrt m) * dist x y := by
  intro A hA x y
  have hdiff : PA A x - PA A y = (x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1) := by
    simp [PA, map_sub]; abel
  rw [hdiff]
  have h1 : ‖x.2 - y.2‖ ≤ dist x y := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  have h2 : ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ ≤
      B_chart * (k : ℝ) * Real.sqrt m * dist x y := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ≤
        B_chart * (k : ℝ) * dist x y := by
      intro i
      change |∑ l : Fin k, A i l * (x.1 - y.1) l| ≤ B_chart * (k : ℝ) * dist x y
      calc |∑ l : Fin k, A i l * (x.1 - y.1) l|
          ≤ ∑ l : Fin k, |A i l * (x.1 - y.1) l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin k, B_chart * dist x y := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            have hAil : |A i l| ≤ B_chart := hA i l
            have hyl : |(x.1 - y.1) l| ≤ dist x y := by
              have hyl1 : ‖(x.1 - y.1) l‖ ≤ ‖x.1 - y.1‖ :=
                PiLp.norm_apply_le (x.1 - y.1) l
              have hyl2 : ‖x.1 - y.1‖ ≤ dist x y := by
                rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
              simpa [Real.norm_eq_abs] using hyl1.trans hyl2
            exact mul_le_mul hAil hyl (abs_nonneg _) hB.le
        _ = B_chart * (k : ℝ) * dist x y := by simp; ring
    have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2 ≤
        (m : ℝ) * (B_chart * (k : ℝ) * dist x y) ^ 2 := by
      calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2
          ≤ ∑ _i : Fin m, (B_chart * (k : ℝ) * dist x y) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = _ := by simp
    calc √(∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2)
        ≤ √((m : ℝ) * (B_chart * (k : ℝ) * dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt m * (B_chart * (k : ℝ) * dist x y) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = B_chart * (k : ℝ) * Real.sqrt m * dist x y := by ring
  calc ‖(x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1)‖
      ≤ ‖x.2 - y.2‖ + ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ := norm_sub_le _ _
    _ ≤ dist x y + B_chart * (k : ℝ) * Real.sqrt m * dist x y := add_le_add h1 h2
    _ = (1 + B_chart * (k : ℝ) * Real.sqrt m) * dist x y := by ring

/-- The scaled displacement between any two points in an incident pair of cells
lies in the ball of positivity. The incidence witness is `x`. -/
private theorem charge_displacement {k m j : ℕ} {B : ℝ} (hB : 0 < B)
    {A : Mat k m} (hA : A ∈ matBox k m B) {x y : Z k m} {u : E m}
    (hu : u ∈ outputCube j (outputCell j (PA A x)))
    (hy : y ∈ spatialCube j (spatialCell j x)) :
    (side j)⁻¹ • (u - PA A y) ∈ Metric.closedBall 0 (chargeRadius k m B) := by
  have hr : 0 < side j := by unfold side; positivity
  have hdx : dist x y ≤ Real.sqrt (max k m) * side j := spatialCube_dist_le rfl hy
  have hdu : dist u (PA A x) ≤ Real.sqrt m * side j := outputCube_dist_le hu rfl
  have hdiff := (charge_PA_lipschitz hB A hA x y).trans
    (mul_le_mul_of_nonneg_left hdx (by positivity))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, ← dist_eq_norm]
  rw [← dist_eq_norm] at hdiff
  refine (dist_triangle u (PA A x) (PA A y)).trans ((add_le_add hdu hdiff).trans ?_)
  unfold chargeRadius
  linarith

private theorem lintegral_by_cell {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (cell : α → ι) (hm : ∀ i, MeasurableSet {x | cell x = i})
    (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' i, ∫⁻ x in {x | cell x = i}, f x ∂μ := by
  have hcover : (⋃ i, {x | cell x = i}) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨cell x, rfl⟩
  rw [← setLIntegral_univ, ← hcover]
  exact lintegral_iUnion hm (pairwise_disjoint_fiber cell) f

/-- Within a fixed output preimage `S`, each occupied spatial cube contributes at
most its source mass. The inequality `a * (b / a) ≤ b` also holds for `a = 0`,
including `0 / 0 = 0`, and needs no finiteness of the individual masses. -/
private theorem charge_spatial {k m : ℕ} (j : ℕ) (μ : Measure (Z k m))
    {σ τ : Measure (Z k m)} (hστ : σ ≤ τ) (S : Set (Z k m)) (g : Z k m → ℝ≥0∞)
    (hg : ∀ x ∈ S, ∀ y ∈ spatialCube j (spatialCell j x), 1 ≤ g y) :
    ∫⁻ x in S, μ (spatialCube j (spatialCell j x)) / τ (spatialCube j (spatialCell j x)) ∂σ
      ≤ ∫⁻ y, g y ∂μ := by
  have hpart := lintegral_by_cell (@spatialCell k m j) (measurableSet_spatialCube j)
  rw [hpart (σ.restrict S), hpart μ g]
  refine tsum_le_tsum fun q ↦ ?_
  have hQ := measurableSet_spatialCube j q
  have hconst : ∀ x ∈ spatialCube j q,
      μ (spatialCube j (spatialCell j x)) / τ (spatialCube j (spatialCell j x)) =
        μ (spatialCube j q) / τ (spatialCube j q) := by
    intro x hx
    rw [show spatialCell j x = q from hx]
  change (∫⁻ x in spatialCube j q, μ (spatialCube j (spatialCell j x)) /
      τ (spatialCube j (spatialCell j x)) ∂σ.restrict S) ≤
    ∫⁻ y in spatialCube j q, g y ∂μ
  rw [setLIntegral_congr_fun hQ hconst, setLIntegral_const, Measure.restrict_apply hQ]
  by_cases h : (spatialCube j q ∩ S).Nonempty
  · obtain ⟨x, hx, hxS⟩ := h
    have hle : σ (spatialCube j q ∩ S) ≤ τ (spatialCube j q) :=
      (measure_mono inter_subset_left).trans (hστ _)
    calc
      _ ≤ μ (spatialCube j q) / τ (spatialCube j q) * τ (spatialCube j q) :=
        mul_le_mul' le_rfl hle
      _ ≤ μ (spatialCube j q) := by rw [mul_comm]; exact ENNReal.mul_div_le
      _ = ∫⁻ _ in spatialCube j q, (1 : ℝ≥0∞) ∂μ := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ y in spatialCube j q, g y ∂μ := by
        apply setLIntegral_mono' hQ
        simpa only [show spatialCell j x = q from hx] using hg x hxS
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- For a fixed direction, first split by output cell. On each such cell the
factor `ν R` converts the spatial comparison into a lower integral over `R`. -/
private theorem charge_fiber {k m : ℕ} (j : ℕ) (A : Mat k m)
    (μ : Measure (Z k m)) (ν : Measure (E m)) {σ τ : Measure (Z k m)} (hστ : σ ≤ τ)
    (G : E m → Z k m → ℝ≥0∞)
    (hG : ∀ x u y, u ∈ outputCube j (outputCell j (PA A x)) →
      y ∈ spatialCube j (spatialCell j x) → 1 ≤ G u y) :
    ∫⁻ x, μ (spatialCube j (spatialCell j x)) *
        ν (outputCube j (outputCell j (PA A x))) / τ (spatialCube j (spatialCell j x)) ∂σ
      ≤ ∫⁻ u, ∫⁻ y, G u y ∂μ ∂ν := by
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [lintegral_by_cell (fun x ↦ outputCell j (PA A x))
        (fun q ↦ hPA (measurableSet_outputCube j q)) σ,
      lintegral_by_cell (@outputCell m j) (measurableSet_outputCube j) ν]
  refine tsum_le_tsum fun q ↦ ?_
  let R := outputCube j q
  let S := PA A ⁻¹' R
  let F := fun x : Z k m ↦ μ (spatialCube j (spatialCell j x)) /
    τ (spatialCube j (spatialCell j x))
  have hF : Measurable F :=
    (measurable_of_countable (fun i ↦ μ (spatialCube j i) / τ (spatialCube j i))).comp
      (measurable_spatialCell j)
  have heq : ∀ x ∈ S, μ (spatialCube j (spatialCell j x)) *
      ν (outputCube j (outputCell j (PA A x))) / τ (spatialCube j (spatialCell j x)) =
        F x * ν R := by
    intro x hx
    dsimp only [F, R]
    rw [show outputCell j (PA A x) = q from hx, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  calc
    _ = ∫⁻ x in S, F x * ν R ∂σ :=
      setLIntegral_congr_fun (hPA (measurableSet_outputCube j q)) heq
    _ = ∫⁻ _ in R, (∫⁻ x in S, F x ∂σ) ∂ν := by
      rw [lintegral_mul_const _ hF, setLIntegral_const]
    _ ≤ ∫⁻ u in R, ∫⁻ y, G u y ∂μ ∂ν := by
      refine setLIntegral_mono' (measurableSet_outputCube j q) fun u hu ↦
        charge_spatial j μ hστ S (G u) ?_
      intro x hx y hy
      refine hG x u y ?_ hy
      rwa [show outputCell j (PA A x) = q from hx]

/-- Joint measurability of the charged product, with the denominator evaluated
against the original kernel `τ`. -/
theorem measurable_cell_charge {k m : ℕ} (j : ℕ) (μ : Measure (Z k m))
    (σ τ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    Measurable (fun p : Mat k m × Z k m ↦
      μ (spatialCube j (spatialCell j p.2)) *
        pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2))) /
        τ p.1 (spatialCube j (spatialCell j p.2))) := by
  have hq : Measurable (fun p : Mat k m × Z k m ↦ μ (spatialCube j (spatialCell j p.2))) :=
    (measurable_of_countable (fun q ↦ μ (spatialCube j q))).comp
      ((measurable_spatialCell j).comp measurable_snd)
  have hp : Measurable (fun p : Mat k m × (Fin m → ℤ) ↦
      pushPAKernel σ p.1 (outputCube j p.2)) :=
    measurable_from_prod_countable_left fun q ↦
      (pushPAKernel σ).measurable_coe (measurableSet_outputCube j q)
  have hf : Measurable (fun p : Mat k m × ((Fin k → ℤ) × (Fin m → ℤ)) ↦
      τ p.1 (spatialCube j p.2)) :=
    measurable_from_prod_countable_left fun q ↦ τ.measurable_coe (measurableSet_spatialCube j q)
  exact (hq.mul (hp.comp (measurable_fst.prodMk
    ((measurable_outputCell j).comp continuous_PA.measurable)))).div
      (hf.comp (measurable_fst.prodMk ((measurable_spatialCell j).comp measurable_snd)))

private theorem charge_mollify_measurable {k m : ℕ} {ψ : E m → ℝ}
    (hψ : SmoothProbDensity m ψ) (r : ℝ) (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun q : Mat k m × E m ↦ ENNReal.ofReal (mollifyProj ψ r μ q.1 q.2)) := by
  have hc : Continuous (fun p : (Mat k m × E m) × Z k m ↦
      dilate m ψ r (p.1.2 - PA p.1.1 p.2)) :=
    continuous_const.mul (hψ.1.continuous.comp
      (((continuous_snd.comp continuous_fst).sub
        (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).const_smul
          r⁻¹))
  exact ENNReal.continuous_ofReal.measurable.comp
    hc.stronglyMeasurable.integral_prod_right.measurable

private theorem charge_mollify_eq {k m : ℕ} {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {r : ℝ} (hr : 0 < r) (μ : Measure (Z k m)) [IsFiniteMeasure μ] (A : Mat k m) (u : E m) :
    ENNReal.ofReal (mollifyProj ψ r μ A u) =
      ∫⁻ y, ENNReal.ofReal (dilate m ψ r (u - PA A y)) ∂μ := by
  have hint : Integrable (fun y : Z k m ↦ dilate m ψ r (u - PA A y)) μ := by
    obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
    have hc : Continuous (fun y : Z k m ↦ dilate m ψ r (u - PA A y)) :=
      continuous_const.mul (hψ.1.continuous.comp ((continuous_const.sub
        (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul r⁻¹))
    refine Integrable.of_bound hc.aestronglyMeasurable (r ^ (-(m : ℝ)) * M) ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [dilate, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  exact ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hψ.2.2.1 _))

private theorem charge_dilate_ge {m : ℕ} {ψ : E m → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) {v : E m} (hv : c ≤ ψ (r⁻¹ • v)) :
    1 ≤ ENNReal.ofReal (c⁻¹ * r ^ m) * ENNReal.ofReal (dilate m ψ r v) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [dilate, Real.rpow_neg hr.le, Real.rpow_natCast, ← mul_assoc, mul_assoc c⁻¹,
    mul_inv_cancel₀ (by positivity : r ^ m ≠ 0), mul_one, le_inv_mul_iff₀ hc, mul_one]
  exact hv

/-- Positive cell comparison with a prescribed density. The kernel `σ` describes
the restricted samples, while `τ` supplies the original individual mass. The
spatial source `μ` can be any finite measure. -/
theorem positive_cell_comparison_of_lower_bound {k m : ℕ} {B : ℝ} (hB : 0 < B)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ v ∈ Metric.closedBall (0 : E m) (chargeRadius k m B), c ≤ ψ v)
    (j : ℕ) (μ : Measure (Z k m)) [IsFiniteMeasure μ] (ξ : Measure (Mat k m))
    (σ τ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (hbox : ξ (matBox k m B)ᶜ = 0) (hστ : ∀ᵐ A ∂ξ, σ A ≤ τ A) :
    ∫⁻ p, μ (spatialCube j (spatialCell j p.2)) *
        pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2))) /
        τ p.1 (spatialCube j (spatialCell j p.2)) ∂(jointSpatialMeasure ξ σ)
      ≤ ENNReal.ofReal (c⁻¹ * side j ^ m) *
        ∫⁻ q, ENNReal.ofReal (mollifyProj ψ (side j) μ q.1 q.2)
          ∂(jointOutputMeasure ξ (pushPAKernel σ)) := by
  have hr : 0 < side j := by unfold side; positivity
  have hbox_ae : ∀ᵐ A ∂ξ, A ∈ matBox k m B := by rw [ae_iff]; exact hbox
  rw [lintegral_jointSpatialMeasure ξ σ (measurable_cell_charge j μ σ τ),
    lintegral_jointOutputMeasure ξ (pushPAKernel σ) (charge_mollify_measurable hψ (side j) μ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hbox_ae, hστ] with A hA hle
  let G := fun (u : E m) (y : Z k m) ↦ ENNReal.ofReal (c⁻¹ * side j ^ m) *
    ENNReal.ofReal (dilate m ψ (side j) (u - PA A y))
  refine (charge_fiber j A μ (pushPAKernel σ A) hle G ?_).trans_eq ?_
  · intro x u y hu hy
    exact charge_dilate_ge hr hc (hlower _ (charge_displacement hB hA hu hy))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro u
    rw [charge_mollify_eq hψ hr μ A u, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- A single even smooth probability density and comparison constant work for
every dyadic scale, every finite source, and every dominated restriction in
the chart. -/
theorem positive_cell_comparison {k m : ℕ} {B : ℝ} (hB : 0 < B) :
    ∃ (ψ : E m → ℝ) (C : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧ 0 < C ∧
      ∀ (j : ℕ) (μ : Measure (Z k m)) [IsFiniteMeasure μ] (ξ : Measure (Mat k m))
        (σ τ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
        [ProbabilityTheory.IsSFiniteKernel σ],
        ξ (matBox k m B)ᶜ = 0 → (∀ᵐ A ∂ξ, σ A ≤ τ A) →
        ∫⁻ p, μ (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2))) /
            τ p.1 (spatialCube j (spatialCell j p.2)) ∂(jointSpatialMeasure ξ σ)
          ≤ ENNReal.ofReal (C * side j ^ m) *
            ∫⁻ q, ENNReal.ofReal (mollifyProj ψ (side j) μ q.1 q.2)
              ∂(jointOutputMeasure ξ (pushPAKernel σ)) := by
  have hR : 0 < chargeRadius k m B := by unfold chargeRadius; positivity
  obtain ⟨ψ, c, hψ, heven, hc, hlower⟩ := exists_even_smoothProbDensity_pos_on_ball m hR
  exact ⟨ψ, c⁻¹, hψ, heven, inv_pos.mpr hc,
    positive_cell_comparison_of_lower_bound hB hψ hc hlower⟩

/-- The positive comparison used in Section 5, which the paper takes from Lemma 2.1 of the
companion Packing dimension and affine sections of zero Hausdorff measure. Here it is stated for a
restriction of the samples. The restricted kernel `σ` determines both masses in the numerator and
both joint measures. Only the denominator uses the original kernel `τ`. There is no ball bound or
positive cell mass hypothesis. -/
theorem prodcharge {k m : ℕ} {B : ℝ} (hB : 0 < B) :
    ∃ (ψ : E m → ℝ) (C : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧ 0 < C ∧
      ∀ (j : ℕ) (ξ : Measure (Mat k m)) (σ τ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
        [ProbabilityTheory.IsSFiniteKernel σ] [IsFiniteMeasure (ξ.bind σ)],
        ξ (matBox k m B)ᶜ = 0 → (∀ᵐ A ∂ξ, σ A ≤ τ A) →
        ∫⁻ p, (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2))) /
            τ p.1 (spatialCube j (spatialCell j p.2)) ∂(jointSpatialMeasure ξ σ)
          ≤ ENNReal.ofReal (C * side j ^ m) *
            ∫⁻ q, ENNReal.ofReal (mollifyProj ψ (side j) (ξ.bind σ) q.1 q.2)
              ∂(jointOutputMeasure ξ (pushPAKernel σ)) := by
  obtain ⟨ψ, C, hψ, heven, hC, hcmp⟩ := positive_cell_comparison (k := k) (m := m) hB
  refine ⟨ψ, C, hψ, heven, hC, ?_⟩
  intro j ξ σ τ _ _
  exact hcmp j (ξ.bind σ) ξ σ τ

end NullSections
