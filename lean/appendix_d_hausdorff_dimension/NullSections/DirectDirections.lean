-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SingularLow
public import NullSections.SingularZero
public import NullSections.Derivative

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open TraceInduction FlagShear

variable {k m j : ℕ}

/-- Select a loss strictly below both margins, then raise the section threshold
while keeping it strictly below the dimension of the compact set. -/
private theorem direct_threshold {K : Set (E (m+k))} {b a d : ℝ}
    (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal)
    (h : ENNReal.ofReal ((m:ℝ)*k - max 0 (min a d)) <
      dimH (exceptional (m := m) (k := k) K j b)) :
    ∃ θ s : ℝ, 0 < θ ∧ θ < a ∧ θ < d ∧ b < s ∧ s < (dimH K).toReal ∧
      ENNReal.ofReal ((m:ℝ)*k - θ) < dimH (exceptional (m := m) (k := k) K j s) := by
  have hX : dimH (exceptional (m := m) (k := k) K j b) ≤ ENNReal.ofReal ((m:ℝ)*k) := by
    refine (dimH_mono (subset_univ _)).trans ?_
    simpa only [Nat.cast_mul] using dimH_Gr_univ_le m k
  obtain ⟨u,_,hlo,hhi⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hθ := sub_pos.mpr (ENNReal.ofReal_lt_ofReal_iff'.mp (hhi.trans_le hX)).1
  have hlt := sub_lt_comm.mp (ENNReal.ofReal_lt_ofReal_iff'.mp hlo).1
  obtain ⟨ha,hd⟩ := lt_min_iff.mp ((lt_max_iff.mp hlt).resolve_left (not_lt.mpr hθ.le))
  rw [exceptional_union K j b ((by positivity : (0:ℝ) ≤ m+(j:ℝ)).trans hb),
    dimH_iUnion] at hhi
  obtain ⟨r,hr⟩ := lt_iSup_iff.mp hhi
  obtain ⟨s,hbs,hs⟩ := exists_between (lt_min r.property hH)
  obtain ⟨hsr,hsH⟩ := lt_min_iff.mp hs
  refine ⟨_,s,hθ,ha,hd,hbs,hsH,?_⟩
  rw [sub_sub_cancel]
  exact hr.trans_le (dimH_mono fun _ hv ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hv)

/-- Exceptional directions from the direct zeroth-order estimate on a selected
component. The second margin ensures that the loss is below `s - 2*m`. -/
theorem exceptional_of_direct_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hz : ∀ (P : Chart k m) (q : ℕ) (s θ B M : ℝ),
      j ≤ q → q < k → (m:ℝ)+q < s → 0 < θ → θ < q → θ < s-2*m →
      0 < B → 0 < M → P.Valid j s B M → FlagShear.Component P q B θ →
      ∀ z : ℝ, s+m ≤ z → DeepZero (singleChart P) z)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-2*m))) := by
  by_contra! hbad
  obtain ⟨θ,s,hθ,hθb,hθd,hbs,hsH,hfail⟩ := direct_threshold hb hH hbad
  have hs := hb.trans_lt hbs
  have hsn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have hdirect : θ < s-2*m := by linarith only [hθd,hbs]
  have ht : θ < s-m-1 := by linarith only [hdirect, show (1:ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨q,hjq,hqk,hθq,hqs,_⟩ := intermediate_rank hs hsn ht
  obtain ⟨P,B,M,hp,hg⟩ := singular_selection hK hm hj s θ hs hsH hθ ht hfail
  obtain ⟨Q,hQ,hgr,⟨component⟩⟩ := select_component hm (hj.trans hjq) hqk hθ hθq hp hg
  have hzQ := hz Q q s θ B M hjq hqk hqs hθ hθq hdirect hQ.bpos hQ.mpos hQ.valid component
  have hk := hj.trans hjk.le
  have hd := singular_differences hk hm hQ.bpos hθ (hθq.trans (Nat.cast_lt.mpr hqk))
    hQ.valid hgr
  obtain ⟨_,hc⟩ := single_common (le_trans (by positivity) hs.le) hQ.mpos hQ.valid
  have htail := product_tail_of_orders hc hQ.bpos hθq hqs hd hzQ fun z hlo _ ha ↦
    DerivativeStep.singular (derivativeStep k m) hk hm hQ.bpos hQ.mpos hQ.valid hs hθ hgr
      hlo ha (hzQ z hlo)
  have hdim := hQ.forces K (htail.exponent (Eventually.of_forall fun _ ↦ rfl))
  linarith only [hdim,hθb,hbs]

end NullSections
