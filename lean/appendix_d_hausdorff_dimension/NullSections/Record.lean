-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Counting pairs of rounded monotone lists -/

/-- Two ordered lists of `n + 1` entries, each nondecreasing with values in `0, …, b`. -/
abbrev MonotoneRecord (n b : ℕ) : Type :=
  {p : (Fin (n + 1) → Fin (b + 1)) × (Fin (n + 1) → Fin (b + 1)) //
    Monotone p.1 ∧ Monotone p.2}

variable {n b : ℕ}

/-- Count the entries below each of the thresholds `1, …, b`. -/
private def recordThresholds (f : Fin (n + 1) → Fin (b + 1)) (t : Fin b) : Fin (n + 2) :=
  ⟨(Finset.univ.filter fun i ↦ f i ≤ t.castSucc).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private theorem le_of_recordThresholds_eq {f g : Fin (n + 1) → Fin (b + 1)}
    (hf : Monotone f) (hg : Monotone g) (h : recordThresholds f = recordThresholds g) :
    f ≤ g := by
  intro i
  by_contra! hi
  -- At the cutoff g i, the initial segment for g contains i and the one for f stops before i.
  let t : Fin b := ⟨(g i).val, Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ (f i).isLt)⟩
  have hsub : (Finset.univ.filter fun j ↦ f j ≤ g i) ⊆
      (Finset.univ.filter fun j ↦ g j ≤ g i) := by
    refine Finset.monotone_filter_right _ ?_
    intro j _ hj
    exact hg (le_of_not_gt fun hij ↦ hi.not_ge ((hf hij.le).trans hj))
  have hlt : recordThresholds f t < recordThresholds g t :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨i, by simp, by simp [hi.not_ge]⟩)
  exact hlt.ne (congrFun h t)

private theorem eq_of_recordThresholds_eq {f g : Fin (n + 1) → Fin (b + 1)}
    (hf : Monotone f) (hg : Monotone g) (h : recordThresholds f = recordThresholds g) :
    f = g :=
  le_antisymm (le_of_recordThresholds_eq hf hg h) (le_of_recordThresholds_eq hg hf h.symm)

/-- Each of the two lists is determined by `b` counts with `n + 2` possible values each. -/
theorem card_monotoneRecord_le (n b : ℕ) :
    Nat.card (MonotoneRecord n b) ≤ (n + 2) ^ (2 * b) := by
  let encode (p : MonotoneRecord n b) := (recordThresholds p.1.1, recordThresholds p.1.2)
  have hinj : Function.Injective encode := by
    intro p q hpq
    exact Subtype.ext (Prod.ext
      (eq_of_recordThresholds_eq p.2.1 q.2.1 (congrArg Prod.fst hpq))
      (eq_of_recordThresholds_eq p.2.2 q.2.2 (congrArg Prod.snd hpq)))
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, two_mul, pow_add] using
    Nat.card_le_card_of_injective encode hinj

/-- An additional choice of a position costs a factor of `n + 1`. -/
theorem card_fin_prod_monotoneRecord_le (n b : ℕ) :
    Nat.card (Fin (n + 1) × MonotoneRecord n b) ≤ (n + 1) * (n + 2) ^ (2 * b) := by
  rw [Nat.card_prod, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (card_monotoneRecord_le n b)

/-! ### A large fiber without a measurability assumption -/

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exists_large_fiber_of_card_le {ι : Type*} [Finite ι] (i₀ : ι)
    (μ : Measure Ω) (g : Ω → ι) {N : ℕ} (hN : Nat.card ι ≤ N) :
    ∃ i, μ univ ≤ μ {x | g x = i} * (N : ℝ≥0∞) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ μ {x | g x = j})
    ⟨i₀, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  calc
    μ univ ≤ μ (⋃ j, {x | g x = j}) := measure_mono fun x _ ↦ mem_iUnion.mpr ⟨g x, rfl⟩
    _ ≤ ∑ j, μ {x | g x = j} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _j : ι, μ {x | g x = i} := Finset.sum_le_sum hi
    _ = μ {x | g x = i} * (Nat.card ι : ℝ≥0∞) := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ _ := mul_le_mul_right (Nat.cast_le.mpr hN) _

private def zeroRecord (n b : ℕ) : MonotoneRecord n b :=
  ⟨(fun _ ↦ 0, fun _ ↦ 0), monotone_const, monotone_const⟩

/-- Some record fiber has at least the average mass guaranteed by the counting bound. -/
theorem exists_large_monotoneRecord_fiber (μ : Measure Ω) (g : Ω → MonotoneRecord n b) :
    ∃ p, μ univ ≤ μ {x | g x = p} * ↑((n + 2) ^ (2 * b) : ℕ) :=
  exists_large_fiber_of_card_le (zeroRecord n b) μ g (card_monotoneRecord_le n b)

/-- The corresponding bound when the fiber also fixes one position. -/
theorem exists_large_fin_prod_monotoneRecord_fiber (μ : Measure Ω)
    (g : Ω → Fin (n + 1) × MonotoneRecord n b) :
    ∃ p, μ univ ≤ μ {x | g x = p} * ↑((n + 1) * (n + 2) ^ (2 * b) : ℕ) :=
  exists_large_fiber_of_card_le (0, zeroRecord n b) μ g (card_fin_prod_monotoneRecord_le n b)

end NullSections
