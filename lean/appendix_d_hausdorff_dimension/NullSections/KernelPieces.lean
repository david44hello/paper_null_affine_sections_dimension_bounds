-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphSlice

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

namespace FlagShear

/-! ### Restriction to bounded potential on graph slices -/

/-- On a ball meeting the restricted set, a point of intersection sees the whole
ball at distance at most twice its radius. This uses the original potential,
so it also works when the unrestricted measure has infinite mass. -/
private theorem ballBound_of_potential {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} {S : Set Y}
    {d C : ℝ} (hd : 0 < d)
    (hS : ∀ U ∈ S, (∫⁻ V, edist U V ^ (-d) ∂μ) ≤ ENNReal.ofReal C) :
    AllScaleBallBound (μ.restrict S) d (C * 2 ^ d) := by
  intro r hr _ x
  rw [Measure.restrict_apply measurableSet_closedBall]
  rcases (Metric.closedBall x r ∩ S).eq_empty_or_nonempty with he | ⟨U, hx, hU⟩
  · rw [he, measure_empty]
    exact zero_le
  refine (measure_mono inter_subset_left).trans ?_
  have hpos : 0 < (2 * r) ^ d := by positivity
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, mul_comm C,
    ENNReal.ofReal_mul hpos.le,
    ← ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
    ← setLIntegral_const]
  refine le_trans ?_ (hS U hU)
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.closedBall x r) _)
  refine setLIntegral_mono' measurableSet_closedBall fun V hV ↦ ?_
  have huv : dist U V ≤ 2 * r := by
    rw [two_mul]
    refine (dist_triangle U x V).trans (add_le_add (Metric.mem_closedBall.mp hx) ?_)
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hV
  rw [ENNReal.rpow_neg, ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), edist_dist]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huv) hd.le)

/-- Restrict each fiber to the corresponding section of a joint measurable set. -/
private def restrictSection {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsSFiniteKernel κ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    Kernel X Y :=
  ⟨fun t ↦ (κ t).restrict (Prod.mk t ⁻¹' S), by
    refine Measure.measurable_of_measurable_coe _ fun T hT ↦ ?_
    simp only [Measure.restrict_apply hT]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) ((measurable_snd hT).inter hS)⟩

variable {k m q j : ℕ} {s θ B M B₀ : ℝ} {Q : Chart k m}

/-- Disjoint potential levels on the unit matrix box. Level `i` takes the
previously unused points of potential at most `i + 1`. Its ball constant
`(i + 1) * 2 ^ d` also bounds the mass, since the box is the closed unit ball.
Both estimates hold at every center. At each center with finite energy and
the stated support, these kernels sum back to the original measure. -/
theorem bounded_potential_pieces {X : Type*} [MeasurableSpace X]
    (κ : Kernel X (Mat q m)) [IsSFiniteKernel κ] {d : ℝ} (hd : 0 < d) :
    ∃ (κi : ℕ → Kernel X (Mat q m)) (D : ℕ → ℝ),
      (∀ i, IsFiniteKernel (κi i)) ∧ (∀ i, 0 < D i) ∧
      (∀ i t, κi i t univ ≤ ENNReal.ofReal (D i) ∧
        AllScaleBallBound (κi i t) d (D i) ∧ ∀ᵐ U ∂κi i t, U ∈ matBox q m 1) ∧
      ∀ t, (∀ᵐ U ∂κ t, U ∈ matBox q m 1) →
        (∫⁻ U, ∫⁻ V, edist U V ^ (-d) ∂κ t ∂κ t) < ∞ → Kernel.sum κi t = κ t := by
  -- Use the topology induced by the entrywise norm for metric balls and edist.
  have : @BorelSpace (Mat q m)
      (inferInstance : EMetricSpace (Mat q m)).toUniformSpace.toTopologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin m → Fin q → ℝ))
  have hbox : matBox q m 1 = Metric.closedBall (0 : Mat q m) 1 := by
    ext U
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    rfl
  let P (w : X × Mat q m) := ∫⁻ V, edist w.2 V ^ (-d) ∂κ w.1
  have hP : Measurable P := by
    have hf : Measurable (fun z : (X × Mat q m) × Mat q m ↦ edist z.1.2 z.2 ^ (-d)) :=
      ((measurable_snd.comp measurable_fst).edist measurable_snd).pow_const _
    exact hf.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  let C (i : ℕ) : ℝ := ↑(i + 1 : ℕ)
  let D (i : ℕ) := C i * 2 ^ d
  let S (i : ℕ) := {w : X × Mat q m | w.2 ∈ matBox q m 1 ∧ P w ≤ ENNReal.ofReal (C i)}
  have hS (i : ℕ) : MeasurableSet (S i) := by
    have hm : MeasurableSet (matBox q m 1) := by rw [hbox]; exact measurableSet_closedBall
    exact (measurable_snd hm).inter (measurableSet_le hP measurable_const)
  have hE := MeasurableSet.disjointed hS
  let κi (i : ℕ) := restrictSection κ (hE i)
  have hbound (i : ℕ) (t : X) : κi i t univ ≤ ENNReal.ofReal (D i) ∧
      AllScaleBallBound (κi i t) d (D i) ∧ ∀ᵐ U ∂κi i t, U ∈ matBox q m 1 := by
    have hb : AllScaleBallBound (κi i t) d (D i) :=
      ballBound_of_potential (μ := κ t) (S := Prod.mk t ⁻¹' disjointed S i) hd
        (fun _ hu ↦ (disjointed_subset S i hu).2)
    have hm : ∀ᵐ U ∂κi i t, U ∈ matBox q m 1 := by
      filter_upwards [ae_restrict_mem (μ := κ t) (measurable_prodMk_left (x := t) (hE i))]
        with U hu using (disjointed_subset S i hu).1
    refine ⟨?_, hb, hm⟩
    rw [hbox] at hm
    refine (measure_mono_ae (hm.mono fun _ hu _ ↦ hu)).trans ?_
    simpa only [Real.one_rpow, mul_one] using hb 1 zero_lt_one le_rfl 0
  refine ⟨κi, D, fun i ↦ ⟨⟨ENNReal.ofReal (D i), ENNReal.ofReal_lt_top,
    fun t ↦ (hbound i t).1⟩⟩, fun i ↦ by unfold D C; positivity, hbound, ?_⟩
  intro t ht henergy
  change Measure.sum (fun i ↦ (κ t).restrict (Prod.mk t ⁻¹' disjointed S i)) = κ t
  rw [← Measure.restrict_iUnion (s := fun i ↦ Prod.mk t ⁻¹' disjointed S i)
    (fun i j hij ↦ (disjoint_disjointed S hij).preimage (Prod.mk t))
    (fun i ↦ measurable_prodMk_left (hE i)), ← preimage_iUnion, iUnion_disjointed]
  apply Measure.restrict_eq_self_of_ae_mem
  have hf : ∀ᵐ U ∂κ t, P (t, U) < ∞ :=
    ae_lt_top (hP.comp measurable_prodMk_left) henergy.ne
  filter_upwards [ht, hf] with U hU hu
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hu.ne
  rw [mem_preimage, mem_iUnion]
  refine ⟨n, hU, ?_⟩
  unfold C
  rw [ENNReal.ofReal_natCast]
  exact hn.le.trans (Nat.cast_le.mpr n.le_succ)

/-- The two inputs to `select_graph_plan` follow from finite fiber energy,
support on the box and the original direction marginal. -/
theorem exists_graph_kernel_pieces {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ]
    (hd : 0 < (m : ℝ) * q - θ)
    (hbox : ∀ᵐ t ∂centerLaw k m q B₀, ∀ᵐ U ∂κ t, U ∈ matBox q m 1)
    (henergy : ∀ᵐ t ∂centerLaw k m q B₀,
      (∫⁻ U, ∫⁻ V, edist U V ^ (-((m : ℝ) * q - θ)) ∂κ t ∂κ t) < ∞)
    (hdir : (tripleLaw (centerLaw k m q B₀) κ).map direction = Q.ξ) :
    ∃ (κi : ℕ → Kernel (Centers k m q) (Mat q m)) (D : ℕ → ℝ),
      (∀ i, IsFiniteKernel (κi i)) ∧ (∀ i, 0 < D i) ∧
      (∀ i, ∀ᵐ t ∂centerLaw k m q B₀, κi i t univ ≤ ENNReal.ofReal (D i) ∧
        AllScaleBallBound (κi i t) ((m : ℝ) * q - θ) (D i) ∧ ∀ᵐ U ∂κi i t, U ∈ matBox q m 1) ∧
      Measure.sum (fun i ↦ (tripleLaw (centerLaw k m q B₀) (κi i)).map direction) = Q.ξ := by
  obtain ⟨κi, D, hfin, hD, hκ, hsum⟩ := bounded_potential_pieces κ hd
  refine ⟨κi, D, hfin, hD, fun i ↦ ae_of_all _ (hκ i), ?_⟩
  have heq : Kernel.sum κi =ᵐ[centerLaw k m q B₀] κ := by
    filter_upwards [hbox, henergy] with t ht he using hsum t ht he
  have hr : Measurable (fun w : Centers k m q × Mat q m ↦ (w.1.1, w.1.2, w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [← hdir]
  unfold tripleLaw
  rw [← Measure.compProd_congr heq, Measure.compProd_sum_right,
    Measure.map_sum hr.aemeasurable, Measure.map_sum measurable_direction.aemeasurable]

/-- Select a positive restriction and retain its dominating finite kernel
with both the uniform ball estimate and the box support. -/
theorem select_graph_plan_of_finite_energy (hv : Q.Valid j s B M) (hp : 0 < Q.mass)
    (hg : DirectionGrowth Q θ) {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ]
    (hd : 0 < (m : ℝ) * q - θ)
    (hbox : ∀ᵐ t ∂centerLaw k m q B₀, ∀ᵐ U ∂κ t, U ∈ matBox q m 1)
    (henergy : ∀ᵐ t ∂centerLaw k m q B₀,
      (∫⁻ U, ∫⁻ V, edist U V ^ (-((m : ℝ) * q - θ)) ∂κ t ∂κ t) < ∞)
    (hdir : (tripleLaw (centerLaw k m q B₀) κ).map direction = Q.ξ) :
    ∃ Q' : Chart k m, Q'.K = Q.K ∧ Q'.σ = Q.σ ∧
      (∃ S, MeasurableSet S ∧ Q'.ξ = Q.ξ.restrict S) ∧
      Q'.Valid j s B M ∧ 0 < Q'.mass ∧ DirectionGrowth Q' θ ∧
      ∃ (a : Plan Q'.ξ q) (ν : Kernel (Centers k m q) (Mat q m)) (D L : ℝ),
        IsFiniteKernel ν ∧ 0 < D ∧ 0 < L ∧
        (∀ᵐ t ∂centerLaw k m q B₀, ν t univ ≤ ENNReal.ofReal D ∧
          AllScaleBallBound (ν t) ((m : ℝ) * q - θ) D ∧ ∀ᵐ U ∂ν t, U ∈ matBox q m 1) ∧
        a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q B₀) ν ∧
        a.CenterBound B₀ (ENNReal.ofReal (L * D)) := by
  obtain ⟨κi, D, hfin, hD, hκ, hsum⟩ :=
    exists_graph_kernel_pieces (Q := Q) hd hbox henergy hdir
  obtain ⟨Q', hK, hσ, hξ, hv', hp', hg', a, i, L, hL, ha, hc⟩ :=
    select_graph_plan hv hp hg hκ hsum
  exact ⟨Q', hK, hσ, hξ, hv', hp', hg', a, κi i, D i, L, hfin i, hD i, hL, hκ i, ha, hc⟩

end FlagShear

end NullSections
