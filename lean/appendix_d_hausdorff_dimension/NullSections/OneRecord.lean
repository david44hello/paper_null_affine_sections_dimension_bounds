-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Record
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### A single list of rounded spatial masses

The thresholds are `M / L ^ n` for `0 ≤ n ≤ b`. A mass below the last threshold
is clipped up to it. We store the largest admissible index, so decreasing masses
give increasing indices. The unused second list in `MonotoneRecord` is zero.
-/

variable {J b : ℕ} {M L : ℝ}

/-- For `q ≤ M`, `0 < M` and `1 < L`, the index of the smallest threshold
greater than or equal to the clipped mass. The default index is zero. -/
def spatialBin (M L : ℝ) (b : ℕ) (q : ℝ) : Fin (b + 1) :=
  ⟨Nat.findGreatest (fun n ↦ max q (M / L ^ b) ≤ M / L ^ n) b,
    Nat.lt_succ_of_le (Nat.findGreatest_le b)⟩

theorem spatialBin_antitone (M L : ℝ) (b : ℕ) : Antitone (spatialBin M L b) := by
  intro q r h
  exact Nat.findGreatest_mono_left (fun _ ht ↦ (max_le_max h le_rfl).trans ht) b

/-- The recorded ceiling covers the clipped mass and costs at most one factor of L.
This also covers the last bin and the degenerate case `b = 0`. -/
theorem spatialBin_bounds (hM : 0 < M) (hL : 1 < L) (b : ℕ) {q : ℝ} (hq : q ≤ M) :
    max q (M / L ^ b) ≤ M / L ^ (spatialBin M L b q).val ∧
    M / L ^ (spatialBin M L b q).val ≤ L * max q (M / L ^ b) := by
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hzero : max q (M / L ^ b) ≤ M / L ^ (0 : ℕ) := by
    rw [pow_zero, div_one]
    exact max_le hq (div_le_self hM.le (one_le_pow₀ hL.le))
  refine ⟨Nat.findGreatest_spec (P := fun n ↦ max q (M / L ^ b) ≤ M / L ^ n)
    (Nat.zero_le b) hzero, ?_⟩
  let n := (spatialBin M L b q).val
  change M / L ^ n ≤ _
  rcases (Nat.le_of_lt_succ (spatialBin M L b q).isLt).eq_or_lt with he | hlt
  · rw [show n = b from he]
    exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (le_trans (by positivity : 0 ≤ M / L ^ b) (le_max_right _ _)) hL.le)
  · have hnext : M / L ^ (n + 1) < max q (M / L ^ b) :=
      lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun k ↦ max q (M / L ^ b) ≤ M / L ^ k) (n := b) (Nat.lt_succ_self n) hlt)
    rw [pow_succ, div_mul_eq_div_div] at hnext
    exact (div_le_iff₀' hL₀).mp hnext.le

variable {Ω : Type*} {Q : Ω → Fin (J + 1) → ℝ}

/-- Store just the spatial masses of a sample at all levels. -/
def spatialRecord (M L : ℝ) (b : ℕ) (Q : Ω → Fin (J + 1) → ℝ)
    (hanti : ∀ x, Antitone (Q x)) (x : Ω) : MonotoneRecord J b :=
  ⟨(fun i ↦ spatialBin M L b (Q x i), fun _ ↦ 0),
    fun _ _ hij ↦ spatialBin_antitone M L b (hanti x hij), monotone_const⟩

theorem le_of_spatialRecord_eq (hM : 0 < M) (hL : 1 < L)
    {hanti : ∀ x, Antitone (Q x)} {x y : Ω}
    (h : spatialRecord M L b Q hanti x = spatialRecord M L b Q hanti y)
    (i : Fin (J + 1)) (hx : Q x i ≤ M) (hy : Q y i ≤ M) :
    Q x i ≤ L * max (Q y i) (M / L ^ b) := by
  have he : spatialBin M L b (Q x i) = spatialBin M L b (Q y i) :=
    congrArg (fun r : MonotoneRecord J b ↦ r.val.1 i) h
  have hxy := (spatialBin_bounds hM hL b hx).1
  rw [he] at hxy
  exact (le_max_left _ _).trans (hxy.trans (spatialBin_bounds hM hL b hy).2)

variable [MeasurableSpace Ω]

theorem measurable_spatialRecord (M L : ℝ) (b : ℕ) (hQ : Measurable Q)
    (hanti : ∀ x, Antitone (Q x)) : Measurable (spatialRecord M L b Q hanti) := by
  have hlist : Measurable (fun x i ↦ spatialBin M L b (Q x i)) :=
    measurable_pi_iff.mpr fun i ↦
      (spatialBin_antitone M L b).measurable.comp (measurable_pi_iff.mp hQ i)
  exact (hlist.prodMk measurable_const).subtype_mk

theorem measurableSet_spatialRecord_fiber (M L : ℝ) (b : ℕ) (hQ : Measurable Q)
    (hanti : ∀ x, Antitone (Q x)) (r : MonotoneRecord J b) :
    MeasurableSet {x | spatialRecord M L b Q hanti x = r} :=
  (measurable_spatialRecord M L b hQ hanti) (measurableSet_singleton r)

variable {S : Set Ω} {g : Ω → Fin (J + 1)}

/-- Select a common side and spatial record. Only an upper bound on the spatial
masses on S is needed. No finiteness condition is imposed on the measure. -/
theorem exists_large_spatialRecord (μ : Measure Ω) (hS : MeasurableSet S)
    (hg : Measurable g) (hQ : Measurable Q) (hanti : ∀ x, Antitone (Q x))
    (hM : 0 < M) (hL : 1 < L) (b : ℕ) (hbound : ∀ x ∈ S, ∀ i, Q x i ≤ M) :
    ∃ T : Set Ω, MeasurableSet T ∧ T ⊆ S ∧ (∃ j, ∀ x ∈ T, g x = j) ∧
      μ S ≤ ↑((J + 1) * (J + 2) ^ (2 * b) : ℕ) * μ T ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i, Q x i ≤ L * max (Q y i) (M / L ^ b) := by
  let key := fun x ↦ (g x, spatialRecord M L b Q hanti x)
  have hkey : Measurable key := hg.prodMk (measurable_spatialRecord M L b hQ hanti)
  obtain ⟨c, hc⟩ := exists_large_fin_prod_monotoneRecord_fiber (μ.restrict S) key
  refine ⟨{x | key x = c} ∩ S, (hkey (measurableSet_singleton c)).inter hS,
    inter_subset_right, ⟨c.1, fun x hx ↦ congrArg Prod.fst hx.1⟩, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply' hS, mul_comm] at hc
    exact hc
  · intro x hx y hy i
    have he : key x = key y := hx.1.trans hy.1.symm
    exact le_of_spatialRecord_eq hM hL (hanti := hanti) (congrArg Prod.snd he) i
      (hbound x hx.2 i) (hbound y hy.2 i)

/-- Transfer a product bound from the witness y to a spatial mass from x.
The cutoff term uses just the uniform output bound. -/
theorem mul_le_of_spatial_le (hM : 0 < M) (hL : 1 < L) {qx qy p f : ℝ}
    (hxy : qx ≤ L * max qy (M / L ^ b)) (hp : 0 ≤ p) (hpM : p ≤ M)
    (hprod : qy * p ≤ f) (hfloor : M ^ 2 / L ^ b ≤ f) : qx * p ≤ L * f := by
  have hL₀ : 0 < L := zero_lt_one.trans hL
  refine (mul_le_mul_of_nonneg_right hxy hp).trans ?_
  rw [mul_assoc, max_mul_of_nonneg _ _ hp]
  refine mul_le_mul_of_nonneg_left (max_le hprod ?_) hL₀.le
  calc
    M / L ^ b * p ≤ M / L ^ b * M := mul_le_mul_of_nonneg_left hpM (by positivity)
    _ = M ^ 2 / L ^ b := by rw [div_mul_eq_mul_div, sq]
    _ ≤ f := hfloor

/-- On the same large piece all cross products are controlled. The output
masses need neither a monotonicity hypothesis nor a measurability hypothesis. -/
theorem exists_large_spatialRecord_mul (μ : Measure Ω) (hS : MeasurableSet S)
    (hg : Measurable g) (hQ : Measurable Q) (hanti : ∀ x, Antitone (Q x))
    (hM : 0 < M) (hL : 1 < L) (b : ℕ) (hbound : ∀ x ∈ S, ∀ i, Q x i ≤ M)
    {P : Ω → Fin (J + 1) → ℝ} {F : Fin (J + 1) → ℝ}
    (hP : ∀ y ∈ S, ∀ i, 0 ≤ P y i ∧ P y i ≤ M)
    (hprod : ∀ y ∈ S, ∀ i, Q y i * P y i ≤ F i)
    (hfloor : ∀ y ∈ S, ∀ i, M ^ 2 / L ^ b ≤ F i) :
    ∃ T : Set Ω, MeasurableSet T ∧ T ⊆ S ∧ (∃ j, ∀ x ∈ T, g x = j) ∧
      μ S ≤ ↑((J + 1) * (J + 2) ^ (2 * b) : ℕ) * μ T ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ i, Q x i ≤ L * max (Q y i) (M / L ^ b)) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i, Q x i * P y i ≤ L * F i := by
  obtain ⟨T, hT, hTS, hj, hmass, hcmp⟩ :=
    exists_large_spatialRecord μ hS hg hQ hanti hM hL b hbound
  refine ⟨T, hT, hTS, hj, hmass, hcmp, ?_⟩
  intro x hx y hy i
  obtain ⟨hp, hpM⟩ := hP y (hTS hy) i
  exact mul_le_of_spatial_le hM hL (hcmp x hx y hy i) hp hpM
    (hprod y (hTS hy) i) (hfloor y (hTS hy) i)

/-! ### Spatial masses in a chart -/

/-- The cube containing a given point shrinks as the dyadic level increases. -/
theorem spatialCube_at_antitone {k m : ℕ} (z : Z k m) :
    Antitone (fun n ↦ spatialCube n (spatialCell n z)) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨ch, he, hsub⟩ := spatialCube_eq_biUnion_children n (spatialCell n z)
  have hz : z ∈ spatialCube n (spatialCell n z) := rfl
  rw [he] at hz
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz
  have heq : spatialCell (n + 1) z = q := hzq
  exact heq.symm ▸ hsub q hq

/-- The original spatial mass of a sample is antitone in the level. -/
theorem Chart.q_antitone {k m : ℕ} (P : Chart k m) (p : Sample k m) :
    Antitone (fun n ↦ P.q n p) := by
  have : IsFiniteMeasure P.avg := by
    unfold Chart.avg
    infer_instance
  intro i j hij
  exact ENNReal.toReal_mono (measure_ne_top P.avg _)
    (measure_mono (spatialCube_at_antitone p.2 hij))

end NullSections
