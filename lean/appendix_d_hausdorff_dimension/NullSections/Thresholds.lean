-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Targets
public import NullSections.Atlas

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {K : Set (E (m+k))}

theorem dimH_finite_E {n : ℕ} (S : Set (E n)) : dimH S ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (dimH_E_le S)

theorem dimH_toReal_le {n : ℕ} (S : Set (E n)) : (dimH S).toReal ≤ n := by
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (dimH_E_le S)

theorem null_dimH_le (K : Set (E (m+k))) (j : ℕ) (V : Gr (m+k) k) :
    dimH (nullSet K j V) ≤ dimH K := dimH_mono fun _ hx ↦ hx.1

theorem point_of_small_dim (h : (dimH K).toReal ≤ (m : ℝ)+j) :
    PointEstimate (m := m) (k := k) K j := by
  refine ae_of_all _ fun V ↦ (null_dimH_le K j V).trans ?_
  exact (ENNReal.ofReal_toReal (dimH_finite_E K)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (h.trans (le_max_left _ _)))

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

theorem exceptional_union (K : Set (E (m+k))) (j : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    exceptional (m := m) (k := k) K j b =
    ⋃ q : {q : ℚ // b < (q:ℝ)}, exceptional (m := m) (k := k) K j (q.val:ℝ) := by
  ext V
  constructor
  · intro hv
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
      ((ENNReal.ofReal_lt_iff_lt_toReal hb (dimH_finite_E (nullSet K j V))).mp hv)
    exact mem_iUnion.mpr ⟨⟨q,hq⟩, (ENNReal.ofReal_lt_iff_lt_toReal (hb.trans hq.le)
      (dimH_finite_E (nullSet K j V))).mpr hq'⟩
  · intro hv
    obtain ⟨q,hq⟩ := mem_iUnion.mp hv
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal q.property.le) hq

/-- Both margins in the statement are strict after selection. -/
theorem exceptional_threshold {b : ℝ} (hb : m + (j : ℝ) ≤ b)
    (h : ENNReal.ofReal ((m : ℝ)*k - directionLoss m (dimH K).toReal b) <
      dimH (exceptional (m := m) (k := k) K j b)) :
    ∃ θ s : ℝ, 0 < θ ∧ θ < 2*b-m-(dimH K).toReal ∧ θ < b-m-1 ∧ b < s ∧
      s < (dimH K).toReal ∧ ENNReal.ofReal ((m : ℝ)*k - θ) <
      dimH (exceptional (m := m) (k := k) K j s) := by
  let X := exceptional (m := m) (k := k) K j b
  have hX : dimH X ≤ ENNReal.ofReal ((m : ℝ)*k) := by
    refine (dimH_mono (subset_univ X)).trans ?_
    simpa only [Nat.cast_mul] using dimH_Gr_univ_le m k
  have hfin : dimH X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX
  have posX : 0 < (dimH X).toReal := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt h)) hfin
  have hX' := ENNReal.ofReal_lt_ofReal_iff (p := (m:ℝ)*k - directionLoss m (dimH K).toReal b) posX
  rw [ENNReal.ofReal_toReal hfin] at hX'
  have hx := hX'.mp h
  have hx' := ENNReal.toReal_le_of_le_ofReal (by positivity) hX
  obtain ⟨θ, hθ, ht⟩ := exists_between
    (show (m:ℝ)*k - (dimH X).toReal < directionLoss m (dimH K).toReal b by linarith)
  have hpos : 0 < θ := by linarith
  have hboth := (lt_max_iff.mp ht).resolve_left (not_lt.mpr hpos.le)
  have hlt : ENNReal.ofReal ((m:ℝ)*k-θ) < dimH X :=
    ((ENNReal.ofReal_lt_ofReal_iff posX).mpr (by linarith : (m:ℝ)*k-θ < (dimH X).toReal)).trans_eq (ENNReal.ofReal_toReal hfin)
  unfold X at hlt
  rw [exceptional_union K j b ((by positivity : (0:ℝ) ≤ m+(j:ℝ)).trans hb), dimH_iUnion] at hlt
  obtain ⟨q,hq⟩ := lt_iSup_iff.mp hlt
  refine ⟨θ, q.val, hpos, (lt_min_iff.mp hboth).1, (lt_min_iff.mp hboth).2,
    q.property, ?_, hq⟩
  by_contra! hK
  have he : exceptional (m := m) (k := k) K j (q.val:ℝ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun V hV ↦ ?_
    exact (not_lt.mpr ((null_dimH_le K j V).trans
      ((ENNReal.ofReal_toReal (dimH_finite_E K)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hK)))) hV
  rw [he, dimH_empty] at hq
  exact (not_lt_of_ge bot_le) hq

theorem intermediate_rank {s θ : ℝ} (hs : m + (j:ℝ) < s)
    (hsn : s < (m:ℝ)+k) (ht : θ < s-m-1) :
    ∃ q : ℕ, j ≤ q ∧ q < k ∧ θ < q ∧ m + (q:ℝ) < s ∧ s ≤ m + (q:ℝ) + 1 := by
  let q := ⌈s - m⌉₊ - 1
  have hc : (1 : ℕ) ≤ ⌈s - m⌉₊ := Nat.ceil_pos.mpr (by linarith [show (0:ℝ) ≤ j by positivity])
  have hq : (q:ℝ) = (⌈s - m⌉₊:ℝ) - 1 := Nat.cast_sub hc |>.trans (by simp)
  have hu := Nat.le_ceil (s - (m:ℝ))
  have hl := Nat.ceil_lt_add_one (show 0 ≤ s - (m:ℝ) by linarith [show (0:ℝ) ≤ j by positivity])
  refine ⟨q, ?_, ?_, by linarith, by linarith, by linarith⟩
  · have hj : j < ⌈s - m⌉₊ := Nat.lt_ceil.mpr (by linarith)
    unfold q
    omega
  · exact_mod_cast (show (q:ℝ) < k by linarith)

end NullSections
