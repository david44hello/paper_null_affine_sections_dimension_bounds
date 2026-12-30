-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphLaws
public import NullSections.SliceBox
public import NullSections.ShortRange

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Direction estimates on a single graph component -/

variable {k m j q : ℕ} {s θ B M : ℝ} {P : Chart k m} {K : Set (E (m+k))}

namespace FlagShear

/-- Select at a strictly smaller loss than the one used in the return argument.
The same Frostman exponent works for both losses on the restricted chart. -/
theorem select_component (hm : 1 ≤ m) (hq : 1 ≤ q) (hqk : q < k)
    (hθ : 0 < θ) (hθq : θ < q)
    (hp : Selected K j s B M P) (hg : DirectionGrowth P θ) :
    ∃ Q : Chart k m, Selected K j s B M Q ∧ DirectionGrowth Q θ ∧
      Nonempty (Component Q q B θ) := by
  obtain ⟨u,D,hu,hD,hbound⟩ := hg
  obtain ⟨θ₀,hlo,hgap⟩ := exists_between
    (max_lt hθ (show (m:ℝ)*k-u < θ by linarith))
  obtain ⟨hpos,hu'⟩ := max_lt_iff.mp hlo
  have hg₀ : DirectionGrowth P θ₀ := ⟨u,D,by linarith,hD,hbound⟩
  have hq₀ := hgap.trans hθq
  obtain ⟨κ,hκ,hdir,hbox,henergy⟩ := FlatSlice.energy_slices (hq.trans hqk.le) hm hq
    hp.bpos hp.valid hpos hq₀ hg₀
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m:ℝ) * q - θ₀ :=
    sub_pos.mpr (hq₀.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hm'))
  have hsupp : ∀ᵐ t ∂centerLaw k m q (B+q), ∀ᵐ U ∂κ t, U ∈ matBox q m 1 := by
    filter_upwards [hbox] with t ht
    filter_upwards [ht] with U hU
    exact fun i l ↦ (hU i l).trans (by norm_num)
  obtain ⟨Q,hK,_,_,hv,hpQ,hgQ,a,ν,E,L,hfin,hE,hL,hballs,hlaw,hcenters⟩ :=
    select_graph_plan_of_finite_energy hp.valid hp.nonzero hg₀ hd hsupp henergy hdir
  obtain ⟨v,F,hv',hF,hball⟩ := hgQ
  exact ⟨Q, ⟨hp.bpos,hp.mpos,hv,hpQ,hK.symm ▸ hp.dim⟩,
    ⟨v,F,by linarith,hF,hball⟩,
    ⟨⟨θ₀,hpos,hgap,a,ν,E,L,hfin,hE,hL,hballs,hlaw,hcenters⟩⟩⟩

/-- The angular differences supply the unsigned estimates. On the signed
range the gain is needed only on records starting at the unsigned threshold. -/
private theorem product_tail_of_gain (hc : Common (singleChart P) j s B M) (hB : 0 < B)
    (hθq : θ < q) (hqs : (m:ℝ)+q < s) (hd : GaussianDifferences (singleChart P) θ)
    (hg : ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → DeepGain (singleChart P) z ((z-θ)/2-m)) :
    ProductTail (singleChart P) (2*s-θ) := by
  have hp : PairingEstimates (singleChart P) s θ := by
    refine ⟨fun z _ _ ↦ hd.unsigned hc z, ?_⟩
    intro z hlo hhi
    exact pairing_of_endpoints hc hd (by linarith)
      ((hg z hlo hhi).endpoints (fixed_floor P))
  obtain ⟨hu,hf⟩ := hp.steps hc hB
  exact product_tail_limit hc hθq hqs hu hf

/-- Use positive orders only when the record demands a gain above two. -/
theorem product_tail_of_orders (hc : Common (singleChart P) j s B M) (hB : 0 < B)
    (hθq : θ < q) (hqs : (m:ℝ)+q < s) (hd : GaussianDifferences (singleChart P) θ)
    (hz : ∀ z : ℝ, s+m ≤ z → DeepZero (singleChart P) z)
    (hu : ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → 2 < (z-θ)/2-m →
      PositiveOrders (singleChart P) z ((z-θ)/2-m)) :
    ProductTail (singleChart P) (2*s-θ) := by
  refine product_tail_of_gain hc hB hθq hqs hd ?_
  intro z hlo hhi
  rcases le_or_gt ((z-θ)/2-m) 2 with ha | ha
  · exact (hz z hlo).gain ha
  exact gain_of_zero_and_orders (hz z hlo) (hu z hlo hhi ha)

/-- One fixed weakening suffices throughout the iteration. For s ≤ m+2+θ
it leaves the loss unchanged. Otherwise the limiting gain is exactly two,
and the upper rank inequality still leaves a strict gap below q. -/
theorem product_tail_of_zero (hc : Common (singleChart P) j s B M) (hB : 0 < B)
    (hθq : θ < q) (hqs : (m:ℝ)+q < s) (hqs' : s ≤ (m:ℝ)+q+1)
    (hd : GaussianDifferences (singleChart P) θ)
    (hz : ∀ z : ℝ, s+m ≤ z → DeepZero (singleChart P) z) :
    ProductTail (singleChart P) (min (2*s-θ) (s+m+2)) := by
  let τ := max θ (s-m-2)
  have hτq : τ < q := max_lt hθq (by linarith)
  have hcap : s-m-2 ≤ τ := le_max_right _ _
  have he : min (2*s-θ) (s+m+2) = 2*s-τ := by
    rw [show s+m+2 = 2*s-(s-m-2) by ring]
    exact (sub_sup θ (s-m-2) (2*s)).symm
  rw [he]
  refine product_tail_of_gain hc hB hτq hqs (hd.weaken (le_max_left _ _)) ?_
  intro z hlo hhi
  exact (hz z hlo).gain (by linarith)

end FlagShear

open FlagShear

private theorem directions_from_component (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hz : SingularZero k m j) (hr : SingularUpper k m j ∨ (dimH K).toReal ≤ (m:ℝ)+4) :
    DirectionEstimate (m := m) (k := k) K j := by
  intro b hb _
  by_contra! hbad
  obtain ⟨θ,s,hθ,hθb,hθ',hbs,hsH,hfail⟩ := exceptional_threshold hb hbad
  have hs := hb.trans_lt hbs
  have hsn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have ht : θ < s-m-1 := by linarith
  obtain ⟨q,hjq,hqk,hθq,hqs,hqs'⟩ := intermediate_rank hs hsn ht
  obtain ⟨P,B,M,hp,hg⟩ := singular_selection hK hm hj s θ hs hsH hθ ht hfail
  have hq := hj.trans hjq
  obtain ⟨Q,hQ,hgr,⟨component⟩⟩ := select_component hm hq hqk hθ hθq hp hg
  have hzQ := hz Q q s θ B M hjq hqk hqs hθ hθq ht hQ.bpos hQ.mpos hQ.valid hgr component
  have hd := singular_differences (hj.trans hjk.le) hm hQ.bpos hθ
    (hθq.trans (Nat.cast_lt.mpr hqk)) hQ.valid hgr
  obtain ⟨_,hc⟩ := single_common (le_trans (by positivity) hs.le) hQ.mpos hQ.valid
  have forces {x : ℝ} (h : ProductTail (singleChart Q) x) : x-m ≤ (dimH K).toReal :=
    hQ.forces K (h.exponent (Eventually.of_forall fun _ ↦ rfl))
  rcases hr with hu | hH
  · have huQ := hu Q s θ B M hs hsn hθ ht hQ.bpos hQ.mpos hQ.valid hgr
    have hp := product_tail_of_orders hc hQ.bpos hθq hqs hd hzQ (fun z h₁ h₂ h₃ ↦ huQ z h₁ h₂ h₃ (hzQ z h₁))
    linarith [forces hp]
  have hp := product_tail_of_zero hc hQ.bpos hθq hqs hqs' hd hzQ
  -- The positive first margin gives 2*b > m+H, so H ≤ m+4 implies H < s+2.
  have hcap : (dimH K).toReal < s+2 := by linarith only [hθ,hθb,hbs,hH]
  apply (not_lt.mpr (forces hp))
  exact lt_sub_iff_add_lt.mpr (lt_min (by linarith only [hθb,hbs]) (by linarith only [hcap]))

/-- Theorem 1.2 from fixed-parameter graph slicing, zeroth-order decay
on strict components, and the positive-order estimates above the cap. -/
theorem directions_of_singular (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hz : SingularZero k m j) (hu : SingularUpper k m j) :
    DirectionEstimate (m := m) (k := k) K j :=
  directions_from_component K hK hm hj hjk hz (Or.inl hu)

/-- Theorem 1.2 for H ≤ m+4, with the same direction loss and no
positive-order hypothesis. -/
theorem directions_of_singular_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hH : (dimH K).toReal ≤ (m:ℝ)+4)
    (hz : SingularZero k m j) :
    DirectionEstimate (m := m) (k := k) K j :=
  directions_from_component K hK hm hj hjk hz (Or.inr hH)

end NullSections
