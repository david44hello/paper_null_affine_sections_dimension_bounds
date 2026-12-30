-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.JetWeights
public import NullSections.GaugeSum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.TraceInduction

/-! ### A common gauge for trace bands through order two

Sum the costs after normalizing each shifted weight.
-/

open LocalTrace (Axis row testBox)
open JetRows (firstWeight shift)

variable {k m j : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u Y : ℕ → ℝ} {L : List (Fin m)} {β : ℝ}

/-- A single cost controls all scales and all points of each test box. -/
def BoxGauge (r : DeepChain R z) (u Y : ℕ → ℝ) (L : List (Fin m)) (b : ℝ) : Prop :=
  ∃ G : ℕ → Weight k m → Tests k m → ℝ,
    (∀ i w, Measurable (G i w)) ∧ (∀ i w x, 0 ≤ G i w x) ∧
    MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) G ∧
    ∀ᶠ i in atTop, ∀ w x A, A < (side (r.level i))⁻¹ → G i w x ≤ A →
      ∀ n, ∀ y ∈ testBox (Y i) n x,
        |(r.Q i).traceBand w.val L (u i) n y.1 y.2| ≤ A * side n ^ b

/-- Uniformity in the weight allows a different reindexing at each level.
Nonnegativity lets every summand use the same threshold as the sum. -/
private theorem collect_box_gauges {ι : Type} [Fintype ι]
    (D : ι → List (Fin m)) (b : ι → ℝ) (W : ι → ℕ → Weight k m → Weight k m)
    (h : ∀ a, BoxGauge r u Y (D a) (b a)) :
    ∃ G : ℕ → Weight k m → Tests k m → ℝ,
      (∀ i w, Measurable (G i w)) ∧ MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) G ∧
      ∀ᶠ i in atTop, ∀ w x A, A < (side (r.level i))⁻¹ → G i w x ≤ A →
        ∀ a n, ∀ y ∈ testBox (Y i) n x,
          |(r.Q i).traceBand (W a i w).val (D a) (u i) n y.1 y.2| ≤ A * side n ^ b a := by
  unfold BoxGauge at h
  choose g hm h0 hs hb using h
  let cost := fun a i w ↦ g a i (W a i w)
  have hmeas (a i w) : Measurable (cost a i w) := hm a i (W a i w)
  have hslow (a) : MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) (cost a) := by
    intro ε hε
    filter_upwards [hs a ε hε] with i hi w using hi (W a i w)
  refine ⟨fun i w x ↦ ∑ a, cost a i w x,
    fun i w ↦ Finset.measurable_fun_sum _ fun a _ ↦ hmeas a i w,
    MaxRank.SlowSquare.sum r.tendsto_level hslow hmeas, ?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi w x A hA hG a
  exact hi a (W a i w) x A hA ((Finset.single_le_sum (f := fun c ↦ cost c i w x)
    (fun c _ ↦ h0 c i (W c i w) x) (Finset.mem_univ a)).trans hG)

/-- Collect the value and first shifts at the center and all ordered second
shifts on the whole box, with a common factor of the squared support radius. -/
theorem Setting.collect_bands (H : Setting R j s B M θ z)
    (hs : ∀ᶠ i in atTop, 1 ≤ Y i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (Y i))
    (h0 : BoxGauge r u Y L (1 + β))
    (h1 : ∀ l : Fin m, BoxGauge r u Y (l :: L) β)
    (h2 : ∀ t l : Fin m, BoxGauge r u Y (t :: l :: L) (β - 1)) :
    ∃ G : ℕ → Weight k m → Tests k m → ℝ,
      (∀ i w, Measurable (G i w)) ∧ MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) G ∧
      ∀ᶠ i in atTop, ∀ w x A, 1 ≤ A → A < (side (r.level i))⁻¹ → G i w x ≤ A →
        (∀ n, |(r.Q i).traceBand w.val L (u i) n x.1 x.2| ≤ Y i ^ 2 * A * side n ^ (1 + β)) ∧
        (∀ n t, |(r.Q i).traceBand (shift t w.val) (row t :: L) (u i) n x.1 x.2| ≤
          Y i ^ 2 * A * side n ^ β) ∧
        (∀ n, ∀ y ∈ testBox (Y i) n x, ∀ t l,
          |(r.Q i).traceBand (shift l (shift t w.val)) (row l :: row t :: L) (u i) n y.1 y.2| ≤
            Y i ^ 2 * A * side n ^ (β - 1)) := by
  let I := Option (Axis k m ⊕ Axis k m × Axis k m)
  let D : I → List (Fin m)
    | none => L
    | some (.inl t) => row t :: L
    | some (.inr (t, l)) => row l :: row t :: L
  let b : I → ℝ
    | none => 1 + β
    | some (.inl _) => β
    | some (.inr _) => β - 1
  let W : I → ℕ → Weight k m → Weight k m
    | none, _, w => w
    | some (.inl t), i, w => firstWeight w (Y i) t
    | some (.inr (t, l)), i, w => firstWeight (firstWeight w (Y i) t) (Y i) l
  have h : ∀ a, BoxGauge r u Y (D a) (b a) := by
    rintro (_ | (t | ⟨t, l⟩))
    · exact h0
    · exact h1 (row t)
    · exact h2 (row l) (row t)
  obtain ⟨G, hm, hslow, hb⟩ := collect_box_gauges D b W h
  refine ⟨G, hm, hslow, ?_⟩
  filter_upwards [hs, hb] with i hi hbi w x A hA hcut hG
  have hv := r.valid H.common i
  have hY := zero_le_one.trans hi.1
  have hx (n : ℕ) : x ∈ testBox (Y i) n x := by
    rw [LocalTrace.mem_testBox_iff]
    simp [div_nonneg (side_pos n).le hY, (side_pos n).le]
  have bound := hbi w x A hcut hG
  refine ⟨fun n ↦ ?_, fun n t ↦ ?_, fun n y hy t l ↦ ?_⟩
  · refine (bound none n x (hx n)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hA) (one_le_pow₀ hi.1))
      (Real.rpow_nonneg (side_pos n).le _)
  · rw [JetRows.first_recover hv hi.1 hi.2 w t _ _ n x, abs_mul, abs_of_nonneg hY, mul_assoc]
    exact mul_le_mul (by rw [sq]; exact le_mul_of_one_le_left hY hi.1)
      (bound (some (.inl t)) n x (hx n)) (abs_nonneg _) (sq_nonneg _)
  · rw [JetRows.second_recover hv hi.1 hi.2 w t l _ _ n y, abs_mul,
      abs_of_nonneg (sq_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound (some (.inr (t, l))) n y hy) (sq_nonneg _)

end NullSections.TraceInduction
