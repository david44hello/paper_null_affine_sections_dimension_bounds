-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Flag

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ}

/-- The flag projection of a compact set is compact. -/
theorem flag_compact (hq : q ≤ k) (A : Mat k m) (U : Ortho k)
    {K : Set (Z k m)} (hk : IsCompact K) : IsCompact (flagMap hq A U '' K) := by
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  exact hk.image (hA.prodMk (continuous_proj hq A U).fst)

/-- The second flag coordinates of a compact set lie in one ball, for all matrices and frames. -/
theorem flag_radius (hq : q ≤ k) {K : Set (Z k m)} (hk : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ (A : Mat k m) (U : Ortho k),
      flagMap hq A U '' K ⊆ (Set.univ : Set (E m)) ×ˢ Metric.closedBall (0 : E q) R := by
  have hp : Continuous (fun p : Ortho k × Z k m ↦ ((p.1, (0 : Mat k m)), p.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hc := ((continuous_proj_joint (m := m) hq).comp hp).fst
  obtain ⟨R, hR, hsub⟩ :=
    ((isCompact_univ.prod hk).image hc).isBounded.subset_closedBall_lt 0 0
  refine ⟨R, hR, ?_⟩
  rintro A U _ ⟨x, hx, rfl⟩
  exact ⟨mem_univ _, hsub ⟨(U, x), ⟨mem_univ _, hx⟩, rfl⟩⟩

private theorem flag_section (hq : q ≤ k) (p : Sample k m) (U : Ortho k)
    (K : Set (Z k m)) :
    {v : E q | (PA p.1 p.2, v) ∈ flagMap hq p.1 U '' K} =
      (fun x : Z k m ↦ coords hq U x.1) '' fiber K p := by
  ext v
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, ⟨hx, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨x, hx, Prod.ext he rfl⟩

private theorem flag_section_null (hq : q ≤ k) (p : Sample k m) (U : Ortho k)
    {K : Set (Z k m)} {j : ℕ} (hj : 1 ≤ j)
    (hz : Measure.hausdorffMeasure (j : ℝ≥0) (fiber K p) = 0) :
    Measure.hausdorffMeasure (j : ℝ≥0)
      {v : E q | (PA p.1 p.2, v) ∈ flagMap hq p.1 U '' K} = 0 := by
  rw [flag_section]
  obtain ⟨L, hL⟩ := lipschitz_proj hq p.1 U
  have hlip : LipschitzWith L (fun x : Z k m ↦ coords hq U x.1) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hd := hL.dist_le_mul x y
    rw [Prod.dist_eq] at hd
    exact (le_max_left _ _).trans hd
  have hj' : 0 < ((j : ℝ≥0) : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hi := hlip.hausdorffMeasure_image_le hj'.le (fiber K p)
  rw [hz, mul_zero] at hi
  exact nonpos_iff_eq_zero.mp hi

/-- At the sampled output the flag section is volume-null in the q retained coordinates, for j ≤
q. -/
theorem flag_null {j : ℕ} {P : Chart k m} {s B M : ℝ}
    (hq : q ≤ k) (hj : 1 ≤ j) (hjq : j ≤ q) (hv : P.Valid j s B M) :
    ∀ᵐ ω ∂draws P, volume {v : E q |
      (PA ω.1.1 ω.1.2, v) ∈ flagMap hq ω.1.1 ω.2 '' P.K} = 0 := by
  have hf : QuasiMeasurePreserving Prod.fst (draws P) P.joint :=
    Measure.quasiMeasurePreserving_fst
  have hdim : ((j : ℝ≥0) : ℝ) ≤ (Module.finrank ℝ (E q) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hjq
  have hac : (volume : Measure (E q)) ≪ Measure.hausdorffMeasure (Module.finrank ℝ (E q) : ℝ) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  filter_upwards [hf.ae hv.zero] with ω hω
  have hz := flag_section_null hq ω.1 ω.2 hj hω
  exact hac (nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_mono hdim _).trans hz.le))

end NullSections
