-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.HyperLaw
public import NullSections.ProductExponent
public import NullSections.SelectFamily
public import NullSections.CapLower
public import NullSections.NullGraph
public import NullSections.MassDim
public import NullSections.Profiles
public import NullSections.Spatial
public import NullSections.Projection
public import NullSections.Rates
public import NullSections.Dimension
public import NullSections.Tube

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l j : ℕ} {d x y : ℝ} {P : Chart k m}

private def projectExcess (y : ℝ) : Set Profile :=
  {u | (∀ n, 0 < u.2.1 n) ∧ Lower (massRate u.2.1) y}

private theorem measurable_projectExcess (y : ℝ) :
    MeasurableSet (projectExcess y) := by
  have hf : Measurable (fun u : Profile => u.2.1) :=
    measurable_fst.comp measurable_snd
  have hp : MeasurableSet {u : Profile | ∀ n, 0 < u.2.1 n} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt measurable_const ((measurable_pi_apply n).comp hf)
  exact hp.inter (measurable_above (fun u : Profile => massRate u.2.1)
    (fun _ _ => y) (measurable_rate hf) (fun _ => measurable_const))

private theorem project_joint_null_iff (R : Chart l m)
    {S : Set (Sample l m)} (hS : MeasurableSet S) :
    R.joint S = 0 ↔ ∀ᵐ A ∂R.ξ, R.σ A (Prod.mk A ⁻¹' S) = 0 := by
  unfold Chart.joint
  rw [jointSpatialMeasure_apply _ _ hS]
  have hfun : Measurable (fun A => R.σ A (Prod.mk A ⁻¹' S)) := by
    have heq : (fun A => R.σ A (Prod.mk A ⁻¹' S)) =
        fun A => ∫⁻ z, S.indicator (1 : Sample l m → ℝ≥0∞) (A,z) ∂R.σ A := by
      funext A
      rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
      congr 1
    rw [heq]
    exact (measurable_const.indicator hS).lintegral_kernel_prod_right'
  exact lintegral_eq_zero_iff hfun

private theorem project_ae_sections (R : Chart l m) {p : Sample l m → Prop}
    (hp : ∀ᵐ v ∂R.joint, p v) :
    ∀ᵐ A ∂R.ξ, ∀ᵐ z ∂R.σ A, p (A,z) := by
  let N := {v | ¬p v}
  have hN : R.joint N = 0 := ae_iff.mp hp
  have hT : R.joint (toMeasurable R.joint N) = 0 := by
    rw [measure_toMeasurable]
    exact hN
  have h := (project_joint_null_iff R (measurableSet_toMeasurable R.joint N)).mp hT
  filter_upwards [h] with A hA
  apply ae_iff.mpr
  exact measure_mono_null
    (fun z hz => subset_toMeasurable R.joint N (show (A,z) ∈ N from hz)) hA

private theorem project_graph_equation (C : Mat l m) (v : Z l m)
    (hv : glueMK m l v ∈ (graphSubspace C).1) :
    Matrix.toEuclideanLin C v.1 = v.2 := by
  change ∃ u : E l,
    glueMK m l (u, Matrix.toEuclideanLin C u) = glueMK m l v at hv
  obtain ⟨u, hu⟩ := hv
  rw [← (glueMK m l).injective hu]

private theorem project_section_subset (C : Mat l m) (K : Set (Z l m))
    (z : Z l m) :
    sectionAt (glueMK m l '' K) (graphSubspace C).1 (glueMK m l z) ⊆
      glueMK m l '' fiber K (C,z) := by
  intro p hp
  obtain ⟨⟨q, hq, rfl⟩, hd⟩ := mem_sectionAt_iff_sub_mem.mp hp
  rw [← map_sub] at hd
  have he := project_graph_equation C (q - z) hd
  change Matrix.toEuclideanLin C (q.1 - z.1) = q.2 - z.2 at he
  rw [map_sub] at he
  refine ⟨q, ⟨hq, ?_⟩, rfl⟩
  change q.2 - Matrix.toEuclideanLin C q.1 =
    z.2 - Matrix.toEuclideanLin C z.1
  calc
    _ = (q.2 - z.2) + z.2 - Matrix.toEuclideanLin C q.1 := by
      rw [sub_add_cancel]
    _ = _ := by
      rw [← he]
      abel

private theorem project_glue_null (C : Mat l m) (K : Set (Z l m))
    (z : Z l m) (hz : z ∈ K)
    (hzero : Measure.hausdorffMeasure (j : ℝ≥0) (fiber K (C,z)) = 0) :
    glueMK m l z ∈ nullSet (glueMK m l '' K) j (graphSubspace C) := by
  have hzero' : Measure.hausdorffMeasure (j : ℝ) (fiber K (C,z)) = 0 := by
    simpa using hzero
  have hi : Measure.hausdorffMeasure (j : ℝ)
      (glueMK m l '' fiber K (C,z)) = 0 := by
    have hL := (glueMK m l).toContinuousLinearMap.lipschitz
    have hle := hL.hausdorffMeasure_image_le
      (show 0 ≤ (j : ℝ) by positivity) (fiber K (C,z))
    refine le_antisymm (hle.trans ?_) bot_le
    simp [hzero']
  have hs := measure_mono_null (project_section_subset C K z) hi
  refine ⟨mem_image_of_mem _ hz, ?_⟩
  simpa using hs

private theorem project_compact_carrier (μ : Measure (Z l m)) [IsFiniteMeasure μ]
    {S : Set (Z l m)} (hS : MeasurableSet S) (hμ : 0 < μ S) :
    ∃ T : Set (Z l m), T ⊆ S ∧ IsCompact T ∧ 0 < μ T := by
  first
  | exact Measure.InnerRegular.innerRegular (μ := μ) hS hμ
  | exact Measure.InnerRegular.innerRegular (μ := μ) hS 0 hμ
  | have happ : ∃ T ⊆ S, IsCompact T ∧ μ (S \ T) < μ S := by
      first
      | apply hS.exists_isCompact_sdiff_lt
      | apply hS.exists_isCompact_diff_lt
      all_goals
        first
        | exact measure_ne_top μ S
        | exact measure_lt_top μ S
        | exact hμ.ne'
        | exact hμ
    obtain ⟨T, hTS, hT, hsmall⟩ := happ
    refine ⟨T, hTS, hT, ?_⟩
    by_contra h
    have hzero : μ T = 0 := le_antisymm (not_lt.mp h) bot_le
    have hsub : S ⊆ (S \ T) ∪ T := by
      intro z hz
      by_cases hzt : z ∈ T
      · exact Or.inr hzt
      · exact Or.inl ⟨hz, hzt⟩
    have hle : μ S ≤ μ (S \ T) + μ T :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hzero, add_zero] at hle
    exact hsmall.not_ge hle

private theorem project_compact_dimension (μ : Measure (Z l m)) [IsFiniteMeasure μ]
    {T : Set (Z l m)} (hT : IsCompact T) (hμT : 0 < μ T) (hy : 0 < y)
    (hc : ∀ᵐ z ∂μ, ∀ t : ℝ, t < y → ∀ᶠ n in atTop,
      (μ (spatialCube n (spatialCell n z))).toReal ≤ side n ^ t) :
    ENNReal.ofReal y ≤ dimH T := by
  have hle : μ.restrict T ≤ μ := Measure.restrict_le_self
  have hon : ∀ᵐ z ∂μ.restrict T, z ∈ T := ae_restrict_mem hT.measurableSet
  have hzero : μ.restrict T Tᶜ = 0 := ae_iff.mp hon
  have hmass : 0 < μ.restrict T univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hμT
  have hmass' : 0 < μ.restrict T T := by
    rw [Measure.restrict_apply hT.measurableSet, inter_self]
    exact hμT
  have hc' : ∀ᵐ z ∂μ.restrict T, ∀ t : ℝ, t < y → ∀ᶠ n in atTop,
      (μ.restrict T (spatialCube n (spatialCell n z))).toReal ≤ side n ^ t := by
    filter_upwards [ae_restrict_of_ae hc] with z hz
    intro t ht
    filter_upwards [hz t ht] with n hn
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (hle (spatialCube n (spatialCell n z)))).trans hn
  apply le_dimH_of_ae_spatialCube_bound (μ := μ.restrict T)
  all_goals first | assumption | exact hT.measurableSet | exact hy.le

private theorem project_graph_mass_lower (hm : 1 ≤ m) (hj : 1 ≤ j)
    (C : Mat l m) (K : Set (Z l m)) (hK : IsCompact K)
    (μ : Measure (Z l m)) [IsFiniteMeasure μ] (hy : 0 < y)
    (hμ : 0 < μ univ) (hon : ∀ᵐ z ∂μ, z ∈ K)
    (hz : ∀ᵐ z ∂μ, Measure.hausdorffMeasure (j : ℝ≥0) (fiber K (C,z)) = 0)
    (hc : ∀ᵐ z ∂μ, ∀ t : ℝ, t < y → ∀ᶠ n in atTop,
      (μ (spatialCube n (spatialCell n z))).toReal ≤ side n ^ t) :
    ENNReal.ofReal y ≤ dimH (nullSet (glueMK m l '' K) j (graphSubspace C)) := by
  let S : Set (Z l m) :=
    {z | z ∈ K ∧ Measure.hausdorffMeasure (j : ℝ≥0) (fiber K (C,z)) = 0}
  have hS : MeasurableSet S :=
    hK.measurableSet.inter (measurable_prodMk_left (measurable_fiber_null hK hj))
  have hfull : S =ᵐ[μ] (univ : Set (Z l m)) := by
    filter_upwards [hon, hz] with z h₁ h₂
    exact ⟨fun _ => mem_univ _, fun _ => ⟨h₁, h₂⟩⟩
  have hpos : 0 < μ S := by
    rw [measure_congr hfull]
    exact hμ
  obtain ⟨T, hTS, hT, hμT⟩ := project_compact_carrier μ hS hpos
  have hd := project_compact_dimension μ hT hμT hy hc
  have hsub : T ⊆ (glueMK m l).symm ''
      nullSet (glueMK m l '' K) j (graphSubspace C) := by
    intro z hzt
    have hzs := hTS hzt
    exact ⟨glueMK m l z, project_glue_null C K z hzs.1 hzs.2,
      (glueMK m l).symm_apply_apply z⟩
  refine hd.trans ((dimH_mono hsub).trans ?_)
  have hL := (glueMK m l).symm.toContinuousLinearMap.lipschitz
  exact hL.dimH_image_le _

private theorem project_restricted_cubes (R : Chart l m) (C : Mat l m)
    {S : Set (Z l m)} (hS : MeasurableSet S)
    (he : ∀ z ∈ S, chartMasses R (C,z) ∈ projectExcess y) :
    ∀ᵐ z ∂(R.σ C).restrict S, ∀ t : ℝ, t < y → ∀ᶠ n in atTop,
      ((R.σ C).restrict S (spatialCube n (spatialCell n z))).toReal ≤ side n ^ t := by
  have hle : (R.σ C).restrict S ≤ R.σ C := Measure.restrict_le_self
  filter_upwards [ae_restrict_mem hS] with z hz
  have hz' := he z hz
  change (∀ n, 0 < R.f n (C,z)) ∧ Lower (fun n => rate n (R.f n (C,z))) y at hz'
  intro t ht
  have hr : ∀ᶠ n in atTop, t ≤ rate n (R.f n (C,z)) := by
    simpa only [sub_sub_cancel] using hz'.2 (y-t) (sub_pos.mpr ht)
  filter_upwards [hr, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hu : R.f n (C,z) ≤ side n ^ t :=
    (le_rate_iff hn' (hz'.1 n)).mp hn
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (hle (spatialCube n (spatialCell n z)))).trans hu

private theorem project_chart_no_excess (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hx : 0 ≤ x) (hxy : x < y) (hb : Bound m l j x)
    (R : Chart l m) {a : ℝ} (hr : SliceLaw R j a) :
    ∀ᵐ v ∂R.joint, chartMasses R v ∈ (projectExcess y)ᶜ := by
  obtain ⟨B, M, _, _, hv, hξ, _⟩ := hr
  have hy : 0 < y := hx.trans_lt hxy
  have hg : ∀ᵐ C ∂R.ξ,
      dimH (nullSet (glueMK m l '' R.K) j (graphSubspace C)) ≤ ENNReal.ofReal x := by
    rw [hξ, matrixLaw]
    apply ae_restrict_of_ae
    exact graph_law (p := fun V : Gr (m+l) l =>
      dimH (nullSet (glueMK m l '' R.K) j V) ≤ ENNReal.ofReal x)
      (hb _ (hv.compact.image (glueMK m l).continuous))
  let T := chartMasses R ⁻¹' projectExcess y
  have hT : MeasurableSet T :=
    measurable_chartMasses R (measurable_projectExcess y)
  have hnull : R.joint T = 0 := by
    apply (project_joint_null_iff R hT).mpr
    filter_upwards [hg, hv.onK, project_ae_sections R hv.zero] with C hC hK hz
    let S := Prod.mk C ⁻¹' T
    have hS : MeasurableSet S := measurable_prodMk_left hT
    change R.σ C S = 0
    by_contra hpos
    have hμ : 0 < (R.σ C).restrict S univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact pos_iff_ne_zero.mpr hpos
    have hon : ∀ᵐ z ∂R.σ C, z ∈ R.K := ae_iff.mpr hK
    have hc := project_restricted_cubes (y := y) R C hS (fun _ hz' => hz')
    have hd := project_graph_mass_lower hm hj C R.K hv.compact
      ((R.σ C).restrict S) hy hμ (ae_restrict_of_ae hon) (ae_restrict_of_ae hz) hc
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hy).mpr hxy)) (hd.trans hC)
  apply ae_iff.mpr
  refine measure_mono_null ?_ hnull
  intro v hv'
  change ¬(chartMasses R v ∈ (projectExcess y)ᶜ) at hv'
  exact not_not.mp hv'

private theorem project_fixed_frame_transfer (family : Family P j d)
    (hj : 1 ≤ j) (hl : l < k) (U : Ortho k)
    (S : Set Profile) (hS : MeasurableSet S)
    (h : ∀ R : Chart l m, SliceLaw R j (loss k d) →
      ∀ᵐ x ∂R.joint, chartMasses R x ∈ S) :
    ∀ᵐ x ∂P.joint, frameMasses P l (x,U) ∈ S := by
  obtain ⟨B,M,s,hB,_,_,_,_,hξ,hz,_⟩ := family.chart
  obtain ⟨D,hD,hsupp⟩ := replace_support P hl.le B hB hz
  have hm : MeasurableSet {x : Sample k m | frameMasses P l (x,U) ∈ S} :=
    measurable_prodMk_right (measurable_frameMasses P hl hS)
  apply (joint_full_iff P hξ hz hm).2
  apply (replace_ae_iff hl.le U (measurable_fiber_ae P hm)).1
  filter_upwards [quotient_slice family hj hl.le U D hD] with A hA
  let R := quotientChart P hl.le A U D
  have hzero : ∀ C ∉ matBox l m D, R.σ C = 0 := by
    intro C hC
    change (P.σ (replaceColumns A U C)).map _ = 0
    rw [hsupp A U C hC, Measure.map_zero]
  have hr := (joint_full_iff R (B := D) rfl hzero (f := fun x => chartMasses R x ∈ S)
    (measurable_chartMasses R hS)).1 (h R hA)
  filter_upwards [hr] with C hC
  have hu : ∀ᵐ y ∂(P.σ (replaceColumns A U C)).map (proj hl.le A U),
      chartMasses R (C,y) ∈ S := hC
  filter_upwards [ae_of_ae_map (continuous_proj hl.le A U).measurable.aemeasurable hu] with x hx
  have heq : chartMasses R (C,proj hl.le A U x) =
      frameMasses P l ((replaceColumns A U C,x),U) := by
    exact Prod.ext (funext fun n => quotientChart_q P hl A U D C x n (hsupp A U))
      (Prod.ext (funext fun n => quotientChart_f P hl A U D C x n)
        (funext fun n => quotientChart_pOut P hl.le A U D C x n))
  exact heq ▸ hx

private theorem project_slice_transfer_aux (family : Family P j d) (hj : 1 ≤ j)
    (hl : l < k) (hsetup : ¬Setup P j d) :
    SliceTransfer P l j (loss k d) := by
  intro S hS h
  have hm : MeasurableSet {a | frameMasses P l a ∉ S} :=
    (measurable_frameMasses P hl hS).compl
  rw [ae_iff, draws, Measure.prod_apply_symm hm, ← lintegral_zero (μ := frameLaw k)]
  exact lintegral_congr_ae (ae_of_all _ fun U =>
    ae_iff.mp (project_fixed_frame_transfer family hj hl U S hS h))

/-- Let x be a bound at plane dimension l with j < l < k. Then the projected individual measures
of a family cannot have a lower exponent y > x at almost every draw. -/
theorem no_excess (hm : 1 ≤ m) (hj : 1 ≤ j) (family : Family P j d) (hjl : j < l) (hlk : l < k)
    (hx : 0 ≤ x) (hxy : x < y) (hb : Bound m l j x)
    (h : ∀ᵐ ω ∂draws P, Lower (fRate P ω l) y) : False := by
  have htransfer : SliceTransfer P l j (loss k d) := by
    by_cases hs : Setup P j d
    · exact slice_transfer hs l (by omega) hlk
    · exact project_slice_transfer_aux family hj hlk hs
  have hbad := htransfer (projectExcess y)ᶜ (measurable_projectExcess y).compl
    (fun R hr => project_chart_no_excess hm hj hx hxy hb R hr)
  have hf : ∀ᵐ ω ∂draws P, False := by
    filter_upwards [hbad, h, Fcell_pos_ae_all P] with ω hω hl hp
    apply hω
    exact ⟨hp l, hl⟩
  have hz : draws P ((univ : Set (Sample k m)) ×ˢ (univ : Set (Ortho k))) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hf)
    intro _ _ hfalse
    exact hfalse
  rw [draws, Measure.prod_prod] at hz
  have hframe : frameLaw k univ = 1 := measure_univ
  rw [hframe, mul_one] at hz
  exact family.positive.ne' hz

private theorem project_selection (cmp : ComparisonInput) {s : ℝ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hs : (m:ℝ)+j ≤ s)
    (hfail : ¬Bound m k j s) :
    ∃ (R : Chart k m) (B M : ℝ), Family R j (s-m) ∧ 0 < B ∧ 0 < M ∧
      R.Valid j s B M ∧
      (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) ((m:ℝ)-loss k (s-m)) M) := by
  have heq : (m:ℝ)+(s-m) = s := by ring
  have hd : (j:ℝ) ≤ s-m := by linarith
  obtain ⟨R, hR⟩ := select_family cmp m k j (s-m) hm hj hjk hd
    (by rw [heq]; exact hfail)
  obtain ⟨B, M, s₀, hB, hM, hs₀, _, hv, _, _, _, hout⟩ := hR.chart
  rw [heq] at hs₀
  refine ⟨R, B, M, hR, hB, hM, ?_, hout⟩
  refine ⟨hv.compact, hv.chart, hv.onK, hv.bounded, ?_, hv.zero⟩
  filter_upwards [hv.growth] with A hA
  exact AllScaleBallBound.mono_exp hM.le hs₀.le hA

/-- Section 6, first projection. The statement Energy holds for the bounds of the paper. -/
theorem energy (cmp : ComparisonInput) : Energy Bound := by
  intro m j b k x hm hj hjb hbk hmx hxb hb
  apply bound_closed
  intro y hxy
  obtain ⟨s, hxs, hs⟩ := exists_between (lt_min hxy hxb)
  obtain ⟨hsy, hsb⟩ := lt_min_iff.mp hs
  refine bound_mono ?_ hsy.le
  by_contra hfail
  obtain ⟨R, B, M, hR, hB, hM, hv, _⟩ :=
    project_selection cmp hm hj (hjb.trans hbk) (hmx.trans hxs.le) hfail
  have hx : 0 ≤ x := (show 0 ≤ (m:ℝ)+j by positivity).trans hmx
  have hspos : 0 < s := hx.trans_lt hxs
  exact no_excess hm hj hR hjb hbk hx hxs hb
    (energy_lower hspos hB hM hv (hj.trans hjb.le) hbk hsb)

/-- Section 6, second projection off one horizontal graph line. The statement WholeBall holds for
the bounds of the paper. -/
theorem whole_ball (cmp : ComparisonInput) : WholeBall Bound := by
  intro m j b s F x hm hj hjb hms hbs hF hFs hFle hxy hb
  by_contra hfail
  obtain ⟨R, B, M, hR, hB, hM, hv, hout⟩ :=
    project_selection cmp hm hj (hjb.trans (Nat.lt_succ_self b)) hms hfail
  have hbp : 0 < (b:ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  have hs : 0 < s := hbp.trans hbs
  have hF' : F ≤ (m:ℝ)-loss (b+1) (s-m) := by
    unfold loss
    push_cast
    linarith
  have hout' : ∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) F M := by
    filter_upwards [hout] with A hA
    exact AllScaleBallBound.mono_exp hM.le hF' hA
  have hy : 0 < (b:ℝ)+(1-(b:ℝ)/s)*F :=
    add_pos hbp (mul_pos (sub_pos.mpr ((div_lt_one hs).mpr hbs)) hF)
  have hb' : Bound m b j (max x 0) := bound_mono hb (le_max_left x 0)
  exact no_excess hm hj hR hjb (Nat.lt_succ_self b) (le_max_right x 0)
    (max_lt hxy hy) hb'
    (whole_lower hs hB hM hv hout' hF hFs (hj.trans hjb.le)
      (Nat.lt_succ_self b) hbs)

end NullSections
