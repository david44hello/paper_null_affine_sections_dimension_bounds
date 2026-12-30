-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Tails

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {b m j : ℕ} {B M p g : ℝ}

/-- The samples for which, at every level n ≥ N, the average cell mass is at most side n ^ (m+g)
and the individual cell mass is at most side n ^ (m+p). -/
def startSet (P : Chart b m) (p g : ℝ) (N : ℕ) : Set (Sample b m) :=
  {x | ∀ n ≥ N, P.q n x ≤ side n ^ ((m : ℝ) + g) ∧
    P.f n x ≤ side n ^ ((m : ℝ) + p)}

/-- The set startSet is measurable. -/
theorem measurableSet_startSet (P : Chart b m) (p g : ℝ) (N : ℕ) :
    MeasurableSet (startSet P p g N) := by
  simp only [startSet, ofPred_forall]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hq : Measurable (P.q n) :=
    ((measurable_of_countable (fun q ↦ P.avg (spatialCube n q))).comp
      ((measurable_spatialCell n).comp measurable_snd)).ennreal_toReal
  have hσ : Measurable (fun x : Mat b m × ((Fin b → ℤ) × (Fin m → ℤ)) ↦
      P.σ x.1 (spatialCube n x.2)) :=
    measurable_from_prod_countable_left fun q ↦ P.σ.measurable_coe (measurableSet_spatialCube n q)
  have hf : Measurable (P.f n) := (hσ.comp (measurable_fst.prodMk
    ((measurable_spatialCell n).comp measurable_snd))).ennreal_toReal
  exact (measurableSet_le hq measurable_const).inter (measurableSet_le hf measurable_const)

/-- A point of the cut in a cell witnesses a bound on the whole original cell. -/
private theorem restrict_cell_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {T S : Set X} (hT : MeasurableSet T) {c : ℝ}
    (h : ∀ x ∈ T, x ∈ S → (μ T).toReal ≤ c) :
    μ.restrict S T ≤ ENNReal.ofReal c := by
  rw [Measure.restrict_apply hT]
  rcases (T ∩ S).eq_empty_or_nonempty with he | ⟨x, hx, hs⟩
  · rw [he, measure_empty]
    exact zero_le
  refine (measure_mono inter_subset_left).trans ?_
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ T)] using ENNReal.ofReal_le_ofReal (h x hx hs)

private theorem startSet_cubes (P : Chart b m) (p g : ℝ) (N : ℕ)
    (n : ℕ) (hn : N ≤ n) (q : (Fin b → ℤ) × (Fin m → ℤ)) :
    let R := P.cut (startSet P p g N) (measurableSet_startSet P p g N)
    R.avg (spatialCube n q) ≤ ENNReal.ofReal (side n ^ ((m : ℝ) + g)) ∧
    ∀ A, R.σ A (spatialCube n q) ≤ ENNReal.ofReal (side n ^ ((m : ℝ) + p)) := by
  let S := startSet P p g N
  let R := P.cut S (measurableSet_startSet P p g N)
  have hq := measurableSet_spatialCube n q
  constructor
  · have hj : R.joint = P.joint.restrict S :=
      jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ S (measurableSet_startSet P p g N)
    rw [← R.snd_map, Measure.map_apply measurable_snd hq, hj]
    apply restrict_cell_le P.joint (measurable_snd hq)
    intro x hx hs
    have h := (hs n hn).1
    unfold Chart.q at h
    rw [show spatialCell n x.2 = q from hx] at h
    rw [← Measure.map_apply measurable_snd hq, P.snd_map]
    exact h
  · intro A
    refine restrict_cell_le (P.σ A) (S := Prod.mk A ⁻¹' S) hq ?_
    intro y hy hs
    have h := (show (A, y) ∈ S from hs) n hn
    simpa only [Chart.f, show spatialCell n y = q from hy] using h.2

/-- Interpolate the dyadic bounds below the starting side. Above it the
total mass bound suffices, with a constant uniform over all such measures. -/
private theorem exists_ball_constant (b m N : ℕ) {s : ℝ} (hs : 0 ≤ s) (L : ℝ) :
    ∃ K : ℝ, ∀ C ≥ K, ∀ μ : Measure (Z b m), μ univ ≤ ENNReal.ofReal L →
      (∀ n ≥ N, ∀ q, μ (spatialCube n q) ≤ ENNReal.ofReal (side n ^ s)) →
      AllScaleBallBound μ s C := by
  obtain ⟨D, hD, hball⟩ := ballBound_of_spatialCube_bound (k := b) (m := m)
  refine ⟨max (D * 2 ^ s) (L / side N ^ s), ?_⟩
  intro C hC μ hmass hcube r hr hr1 x
  obtain ⟨hsmall, hlarge⟩ := max_le_iff.mp hC
  rcases le_total r (side N) with hrN | hrN
  · have hside (n : ℕ) : side n = (1 / 2 : ℝ) ^ n := by
      simp [side, zpow_neg, one_div, inv_pow]
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt : (1 / 2 : ℝ) < 1 := by norm_num
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr1 hhalf hlt
    rw [hside] at hrN
    have hn : N ≤ n := Nat.lt_succ_iff.mp
      ((pow_right_strictAnti₀ hhalf hlt).lt_iff_gt.mp (hlo.trans_le hrN))
    rw [← hside] at hhi
    have h2 : side n ≤ 2 * r := by
      rw [hside]
      rw [pow_succ] at hlo
      linarith
    refine (measure_mono (Metric.closedBall_subset_closedBall hhi)).trans
      ((hball n μ _ (Real.rpow_nonneg (side_pos n).le _) (hcube n hn) x).trans
        (ENNReal.ofReal_le_ofReal ?_))
    calc
      D * side n ^ s ≤ D * (2 * r) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos n).le h2 hs) hD.le
      _ = D * 2 ^ s * r ^ s := by rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]
      _ ≤ C * r ^ s := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr.le s)
  · have hC0 : 0 ≤ C := le_trans (by positivity) hsmall
    refine (measure_mono (subset_univ _)).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (side_pos N) s)).mp hlarge).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos N).le hrN hs) hC0)

/-- The restriction of a chart to startSet has individual ball exponent m + p and average ball
exponent m + g, with one constant that also bounds the mass of the direction law. -/
theorem startSet_cut {P : Chart b m} (hP : P.Valid j 0 B M) (_hB : 0 < B) (hM : 0 < M)
    (hp : 0 < p) (hg : 0 < g) (N : ℕ) :
    let R := P.cut (startSet P p g N) (measurableSet_startSet P p g N)
    ∃ M' : ℝ, M ≤ M' ∧ Common (fun _ Q => Q = R) j ((m : ℝ) + p) B M' ∧
      AllScaleBallBound R.avg ((m : ℝ) + g) M' := by
  let R := P.cut (startSet P p g N) (measurableSet_startSet P p g N)
  have hv : R.Valid j 0 B M := hP.cut (measurableSet_startSet P p g N)
  have hmp : 0 ≤ (m : ℝ) + p := by positivity
  have hmg : 0 ≤ (m : ℝ) + g := by positivity
  obtain ⟨Kp, hind⟩ := exists_ball_constant b m N hmp M
  obtain ⟨Kg, havg⟩ := exists_ball_constant b m N hmg (R.avg univ).toReal
  let M' := max (max M (R.ξ univ).toReal) (max Kp Kg)
  have hMM' : M ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
  have hξ : (R.ξ univ).toReal ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
  have hKp : Kp ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hKg : Kg ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M', hMM', ⟨hM.trans_le hMM', hmp, ?_, ?_⟩, ?_⟩
  · rintro _ Q rfl
    refine ⟨hv.compact, hv.chart, hv.onK, ?_, ?_, hv.zero⟩
    · filter_upwards [hv.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hMM')
    · filter_upwards [hv.bounded] with A hA
      exact hind M' hKp (R.σ A) hA fun n hn q ↦ (startSet_cubes P p g N n hn q).2 A
  · rintro _ Q rfl
    exact (ENNReal.ofReal_toReal (measure_ne_top R.ξ univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hξ)
  · exact havg M' hKg R.avg (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le
      fun n hn q ↦ (startSet_cubes P p g N n hn q).1

end NullSections
