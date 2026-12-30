-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Targets
public import NullSections.Atlas

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {K : Set (E (m+k))}

/-- Subsets of Euclidean space have finite Hausdorff dimension. -/
theorem dimH_finite_E {n : ℕ} (S : Set (E n)) : dimH S ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (dimH_E_le S)

/-- The Hausdorff dimension as a real number is at most n. -/
theorem dimH_toReal_le {n : ℕ} (S : Set (E n)) : (dimH S).toReal ≤ n := by
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (dimH_E_le S)

/-- The points on null sections have at most the dimension of K. -/
theorem null_dimH_le (K : Set (E (m+k))) (j : ℕ) (V : Gr (m+k) k) :
    dimH (nullSet K j V) ≤ dimH K := dimH_mono fun _ hx ↦ hx.1

/-- If PointEstimate fails for K, there is a number s strictly between m + j and the dimension of
K that is not a bound for almost every plane, and the dimension of K is below 2s - m. -/
theorem point_threshold (_hm : 1 ≤ m)
    (h : ¬ PointEstimate (m := m) (k := k) K j) :
    ∃ s : ℝ, m + (j : ℝ) < s ∧ s < (dimH K).toReal ∧ (dimH K).toReal < 2*s-m ∧
      ¬ ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
        dimH (nullSet K j V) ≤ ENNReal.ofReal s := by
  let b := pointBound m j (dimH K).toReal
  let μ := grassmannian (m+k) k (Nat.le_add_left k m)
  have hb : m + (j : ℝ) ≤ b := le_max_left _ _
  have hb' : (m + (dimH K).toReal)/2 ≤ b := le_max_right _ _
  have hb0 : 0 ≤ b := (by positivity : (0 : ℝ) ≤ m + (j : ℝ)).trans hb
  have existsq : ∃ q : ℚ, b < q ∧
      ¬ ∀ᵐ V ∂μ, dimH (nullSet K j V) ≤ ENNReal.ofReal (q:ℝ) := by
    by_contra! hno
    apply h
    have hall (q : {q : ℚ // b < (q:ℝ)}) :
        ∀ᵐ V ∂μ, dimH (nullSet K j V) ≤ ENNReal.ofReal (q.val:ℝ) := by
      exact hno q.val q.property
    filter_upwards [ae_all_iff.mpr hall] with V hV
    change dimH (nullSet K j V) ≤ ENNReal.ofReal b
    by_contra! hlt
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
      ((ENNReal.ofReal_lt_iff_lt_toReal hb0 (dimH_finite_E (nullSet K j V))).mp hlt)
    exact (not_lt.mpr (hV ⟨q,hq⟩)) ((ENNReal.ofReal_lt_iff_lt_toReal (hb0.trans hq.le) (dimH_finite_E (nullSet K j V))).mpr hq')
  obtain ⟨q,hq,hq'⟩ := existsq
  refine ⟨q, hb.trans_lt hq, ?_, by linarith, hq'⟩
  by_contra! hK
  exact hq' (ae_of_all _ fun V ↦ (null_dimH_le K j V).trans
    ((ENNReal.ofReal_toReal (dimH_finite_E K)).symm.le.trans (ENNReal.ofReal_le_ofReal hK)))

end NullSections
