-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Diagonal
public import NullSections.Results
public import NullSections.AngularPairing
public import NullSections.FlagInput
public import NullSections.Heat

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {m k j q : ℕ} {s θ z α : ℝ} {R : ClassOf k m}

/-- Zeroth-order estimate at the deeper side. -/
def DeepZero (R : ClassOf k m) (z : ℝ) : Prop :=
  ∀ r : DeepChain R z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    (r.Q i).gaussian (r.level i) ≤ side (r.level i) ^ c

/-- No derivative estimate is needed when the required decay exponent is at most two. -/
theorem DeepZero.gain (h : DeepZero R z) (hα : α ≤ 2) : DeepGain R z α := by
  intro r
  obtain ⟨c,hc,hc'⟩ := h r
  refine ⟨c,hc,?_⟩
  filter_upwards [hc'] with i hi j _ hj
  have hj' : (j:ℝ) < 1 := by linarith
  have he : j < 1 := by exact_mod_cast hj'
  rw [Nat.lt_one_iff.mp he]
  simpa [KPlane.dop, abs_of_nonneg ((r.Q i).gaussian_nonneg _)] using hi

/-- The remaining estimates for ordinary matrix law in the original graph chart. -/
def MatrixGain (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    ∀ z : ℝ, s+m ≤ z → z < 2*s → DeepGain (largeProblems k m j s B M C) z (z/2-m)

/-- The remaining estimates on a single positive slice. -/
def SlicedGain (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
    DirectionGrowth P θ → Sliced P q θ hq →
    ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → DeepGain (singleChart P) z ((z-θ)/2-m)

theorem MatrixGain.matrix_return (h : MatrixGain k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ) < s) : MatrixReturn k m j s := by
  apply matrix_return_of_endpoints hk hm hs
  intro B M C hB hM hC z hlo hhi
  exact (h B M C hB hM hC z hlo hhi).endpoints (large_floor _ _ _ _ _ _ hC)

theorem SlicedGain.flag_pairing {hq : q ≤ k} (h : SlicedGain k m j q s θ hq)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hs : m+θ < s)
    (ht : 0 < θ) (htk : θ < k) : FlagPairing k m j q s θ hq := by
  apply flag_pairing_of_endpoints hk hm hs ht htk
  intro P B M hb hM hv hg hf z hlo hhi
  exact (h P B M hb hM hv hg hf z hlo hhi).endpoints (fixed_floor P)

/-- In the dimension range H ≤ m+2 the almost-everywhere claim for length-zero
sections requires only the small positive convolution. -/
theorem length_bound_of_deep_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ m+2)
    (h : ∀ s : ℝ, (m:ℝ)+1 < s → s < (dimH K).toReal →
      ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
      ∀ z : ℝ, s+m ≤ z → z < 2*s → DeepZero (largeProblems k m 1 s B M C) z) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal ((m:ℝ)+1) := by
  have hp : PointEstimate (m := m) (k := k) K 1 := by
    by_contra hno
    obtain ⟨x,hx,hxH,hH',hfail⟩ := point_threshold hm hno
    obtain ⟨P,B,M,hP,hd⟩ := invariant_selection hK le_rfl x hx hxH hfail
    have hx' : (m:ℝ)+1 < x := by simpa using hx
    have hg : MatrixGain k m 1 x := by
      intro B M C hb hM hC z hlo hhi
      exact (h x hx' hxH B M C hb hM hC z hlo hhi).gain (by linarith)
    have he := hg.matrix_return (by omega) hm (by linarith)
    have hprod := product_given_return P hm le_rfl hk hx hP.bpos hP.mpos hP.valid hd he
    exact hH'.not_ge (hP.forces K ((productEstimate_iff_lowerLogExponent _ _).mpr hprod).1)
  simpa [PointEstimate, pointBound, max_eq_left (by linarith :
    ((m:ℝ)+(dimH K).toReal)/2 ≤ m+1)] using hp

end NullSections
