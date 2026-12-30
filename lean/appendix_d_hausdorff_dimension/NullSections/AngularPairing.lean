-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.AngularSource
public import NullSections.SingularDop
public import NullSections.GeneralUnsigned
public import NullSections.Return
public import NullSections.SlicePiece

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j q : ℕ} {θ B M s : ℝ} {P : Chart k m}

/-- The Gaussian finite differences on a fixed chart obey the single-loss estimate.
No slicing assumption is needed for this step. -/
theorem singular_differences (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B)
    (hθ : 0 < θ) (htk : θ < k) (hv : P.Valid j s B M) (hg : DirectionGrowth P θ) :
    GaussianDifferences (singleChart P) θ := by
  obtain ⟨r,hr,hK⟩ := hv.compact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨S,hS,hsource⟩ := angular_source hk hm hθ htk hg hB hv.chart hr
  obtain ⟨C,hC,hbound⟩ := integrated_dop_singular k m θ S hS.le
  refine ⟨C,hC,?_⟩
  intro n P' hP T hT i X Y
  change P' = P at hP
  subst P'
  intro Q hX hY hx hy
  have hQR : Q.avg (Metric.closedBall 0 r)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK) (hv.cut hT).avg_on_K
  exact hbound Q i X Y hX hY (hsource Q rfl hQR _ X (side_pos i) (side_le_one i) hX hx) hy

/-- Cancellation at one terminal scale for each record of a selected flag piece. -/
def FlagEndpoints (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
    DirectionGrowth P θ → Sliced P q θ hq →
    ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → Endpoints (singleChart P) z ((z-θ)/2-m)

theorem flag_pairing_of_endpoints (hk : 1 ≤ k) (hm : 1 ≤ m) (hs : m + θ < s)
    (hθ : 0 < θ) (htk : θ < k) {hq : q ≤ k} (h : FlagEndpoints k m j q s θ hq) :
    FlagPairing k m j q s θ hq := by
  intro P B M hb hM hv hg hflag
  have hd := singular_differences hk hm hb hθ htk hv hg
  obtain ⟨_,hc⟩ := single_common (by linarith [show 0 ≤ (m:ℝ) by positivity]) hM hv
  constructor
  · exact fun z _ _ ↦ hd.unsigned hc z
  intro z hlo hhi
  exact pairing_of_endpoints hc hd (by linarith) (h P B M hb hM hv hg hflag z hlo hhi)

end NullSections
