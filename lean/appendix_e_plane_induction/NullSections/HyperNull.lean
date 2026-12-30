-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.SphereCap
public import NullSections.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j : ℕ}

private lemma continuous_inner_normal (hk : 1 ≤ k) (h : E k) :
    Continuous fun V : Ortho k => inner ℝ (normal hk V) h := by
  have hn : Continuous fun V : Ortho k => normal hk V := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    change Continuous fun V : Ortho k => ((V : Matrix (Fin k) (Fin k) ℝ).mulVec
      (EuclideanSpace.single (⟨0,hk⟩ : Fin k) (1:ℝ)).ofLp) i
    unfold Matrix.mulVec dotProduct
    refine continuous_finsetSum _ fun l _ => ?_
    exact (continuous_subtype_val.matrix_elem i l).mul continuous_const
  exact hn.inner continuous_const

/-- The strip bound, also at width zero. -/
private lemma strip (hk : 1 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ (h : E k) (ρ : ℝ) (δ : ℝ≥0∞), 0 < ρ →
    ρ ≤ ‖h‖ → frameLaw k {V | ENNReal.ofReal |inner ℝ (normal hk V) h| ≤ δ} ≤
      ENNReal.ofReal (K/ρ) * δ := by
  obtain ⟨K, hK, hcap⟩ := sphere_cap k 1 le_rfl hk
  refine ⟨K, hK, fun h ρ δ hρ hh => ?_⟩
  have hn : 0 < ‖h‖ := hρ.trans_le hh
  have hh0 : h ≠ 0 := norm_pos_iff.mp hn
  have hKρ : 0 < K/ρ := div_pos hK hρ
  rcases eq_or_ne δ ∞ with rfl | hδ
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hKρ).ne']
    exact le_top
  have each (ε : ℝ) (hε : 0 < ε) :
      frameLaw k {V | ENNReal.ofReal |inner ℝ (normal hk V) h| ≤ δ} ≤
        ENNReal.ofReal (K/ρ*(δ.toReal+ε)) := by
    have hδ0 : 0 < δ.toReal+ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    refine (measure_mono fun V hV => ?_).trans ((hcap h (δ.toReal+ε) hh0 hδ0).trans ?_)
    · change ‖coords hk V h‖ ≤ _
      rw [coords_one]
      have := (ENNReal.ofReal_le_iff_le_toReal hδ).mp hV
      linarith
    · apply ENNReal.ofReal_le_ofReal
      rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      gcongr
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (K/ρ*(δ.toReal+ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (K/ρ*(δ.toReal+0)))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun ε : ℝ => K/ρ*(δ.toReal+ε))).tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => each ε hε)
  rwa [add_zero, ENNReal.ofReal_mul hKρ.le, ENNReal.ofReal_toReal hδ] at h1

/-- The part of the set at horizontal distance at least ρ from the sample. -/
private lemma annulus_null (hk : 1 ≤ k) (hj : 1 ≤ j) (x : Z k m) (N : Set (Z k m)) {ρ : ℝ}
    (hρ : 0 < ρ) (hN : ∀ y ∈ N, ρ ≤ ‖y.1-x.1‖)
    (h0 : Measure.hausdorffMeasure (j:ℝ≥0) N = 0) :
    ∀ᵐ V ∂frameLaw k, Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0)
      {y ∈ N | inner ℝ (normal hk V) (y.1-x.1) = 0} = 0 := by
  classical
  obtain ⟨K, hK, hstrip⟩ := strip hk
  let r : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞)^n
  have hr (n : ℕ) : 0 < r n := ENNReal.pow_pos (by simp) n
  have hr0 : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp [ENNReal.inv_lt_one])
  have cover (n : ℕ) : ∃ t : ℕ → Set (Z k m), N ⊆ ⋃ a, t a ∧ (∀ a, Metric.ediam (t a) ≤ r n) ∧
      ∑' a, ⨆ _ : (t a).Nonempty, Metric.ediam (t a) ^ ((j:ℝ≥0):ℝ) < r n := by
    have h := h0.le
    rw [Measure.hausdorffMeasure_apply] at h
    obtain ⟨t, h1, h2, h3⟩ := by
      simpa only [iInf_lt_iff] using (le_iSup₂ (r n) (hr n)).trans_lt (h.trans_lt (hr n))
    exact ⟨t, h1, h2, h3⟩
  choose t hcov hdiam hsum using cover
  let c : ℕ → ℕ → Z k m := fun n a => if h : (t n a ∩ N).Nonempty then h.some else x
  let D : ℕ → ℕ → Set (Ortho k) := fun n a => if (t n a ∩ N).Nonempty then
    {V | ENNReal.ofReal |inner ℝ (normal hk V) ((c n a).1-x.1)| ≤ Metric.ediam (t n a)} else ∅
  have hD (n a : ℕ) : MeasurableSet (D n a) := by
    simp only [D]
    split
    · exact measurableSet_le ((continuous_inner_normal hk _).abs.measurable.ennreal_ofReal)
        measurable_const
    · exact MeasurableSet.empty
  let g : ℕ → ℕ → Ortho k → ℝ≥0∞ := fun n a =>
    (D n a).indicator fun _ => Metric.ediam (t n a) ^ (j-1)
  have hg (n a : ℕ) : Measurable (g n a) := measurable_const.indicator (hD n a)
  have hterm (n a : ℕ) : ∫⁻ V, g n a V ∂frameLaw k ≤ ENNReal.ofReal (K/ρ) *
      ⨆ _ : (t n a).Nonempty, Metric.ediam (t n a) ^ ((j:ℝ≥0):ℝ) := by
    simp only [g]
    rw [lintegral_indicator_const (hD n a)]
    by_cases hne : (t n a ∩ N).Nonempty
    · have hc : c n a ∈ t n a ∩ N := by
        simp only [c, dif_pos hne]
        exact hne.some_mem
      have hs := hstrip ((c n a).1-x.1) ρ (Metric.ediam (t n a)) hρ (hN _ hc.2)
      have hDe : D n a = {V | ENNReal.ofReal |inner ℝ (normal hk V) ((c n a).1-x.1)| ≤
          Metric.ediam (t n a)} := if_pos hne
      rw [← hDe] at hs
      rw [ciSup_pos ⟨_, hc.1⟩, NNReal.coe_natCast, ENNReal.rpow_natCast]
      calc Metric.ediam (t n a) ^ (j-1) * frameLaw k (D n a)
          ≤ Metric.ediam (t n a) ^ (j-1) * (ENNReal.ofReal (K/ρ) * Metric.ediam (t n a)) := by
            gcongr
        _ = ENNReal.ofReal (K/ρ) * (Metric.ediam (t n a) ^ (j-1) * Metric.ediam (t n a)) := by ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hj]
    · have hDe : D n a = ∅ := if_neg hne
      rw [hDe, measure_empty, mul_zero]
      exact zero_le
  let G : ℕ → Ortho k → ℝ≥0∞ := fun n V => ∑' a, g n a V
  have hG (n : ℕ) : Measurable (G n) := by
    simp only [G]
    fun_prop
  have hGi (n : ℕ) : ∫⁻ V, G n V ∂frameLaw k ≤ ENNReal.ofReal (K/ρ) * r n := by
    simp only [G]
    rw [lintegral_tsum fun a => (hg n a).aemeasurable]
    refine (ENNReal.tsum_le_tsum (hterm n)).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact (hsum n).le
  have hfin : ∫⁻ V, ∑' n, G n V ∂frameLaw k ≠ ∞ := by
    rw [lintegral_tsum fun n => (hG n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hGi)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp only [r]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_lt_top (by fun_prop) hfin] with V hV
  have hlim : Tendsto (fun n => G n V) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hV.ne
  set T := {y ∈ N | inner ℝ (normal hk V) (y.1-x.1) = 0} with hT
  -- a cover member that meets the hyperplane is hit
  have hit (n a : ℕ) (y : Z k m) (hy : y ∈ T) (hya : y ∈ t n a) : V ∈ D n a := by
    have hne : (t n a ∩ N).Nonempty := ⟨y, hya, hy.1⟩
    have hc : c n a ∈ t n a ∩ N := by
      simp only [c, dif_pos hne]
      exact hne.some_mem
    have hDe : D n a = {V | ENNReal.ofReal |inner ℝ (normal hk V) ((c n a).1-x.1)| ≤
        Metric.ediam (t n a)} := if_pos hne
    rw [hDe, mem_setOf_eq]
    refine le_trans ?_ (Metric.edist_le_ediam_of_mem hc.1 hya)
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have he : inner ℝ (normal hk V) ((c n a).1-x.1) =
        inner ℝ (normal hk V) ((c n a).1-y.1) := by
      have h1 : (c n a).1-x.1 = ((c n a).1-y.1)+(y.1-x.1) := by abel
      rw [h1, inner_add_right, hy.2, add_zero]
    have hnorm : ‖normal hk V‖ = 1 := by
      rw [normal, LinearIsometryEquiv.norm_map]
      exact (PiLp.norm_single _ _ _ _).trans norm_one
    rw [he]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnorm, one_mul, ← dist_eq_norm]
    exact le_max_left _ _
  by_cases hj1 : j = 1
  · -- no cover member is hit at a deep level
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
    have hempty : T = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov n hy.1)
      have h1 : g n a V = 1 := by
        simp only [g]
        rw [indicator_of_mem (hit n a y hy ha), hj1, Nat.sub_self, pow_zero]
      exact absurd (h1.symm.le.trans (ENNReal.le_tsum (f := fun a => g n a V) a)) (not_le.mpr hn)
    rw [hempty, measure_empty]
  · have hj2 : 2 ≤ j := by omega
    rw [max_eq_right (by omega : 1 ≤ j-1)]
    have hp : (0:ℝ) < (((j-1:ℕ):ℝ≥0):ℝ) := by
      rw [NNReal.coe_natCast]
      exact_mod_cast (by omega : 0 < j-1)
    let t' : ℕ → ℕ → Set (Z k m) := fun n a => if V ∈ D n a then t n a else ∅
    have hle := Measure.hausdorffMeasure_le_liminf_tsum (((j-1:ℕ):ℝ≥0):ℝ) T r hr0 t'
      (Eventually.of_forall fun n a => by
        simp only [t']
        split
        · exact hdiam n a
        · rw [Metric.ediam_empty]; exact zero_le)
      (Eventually.of_forall fun n y hy => by
        obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov n hy.1)
        refine mem_iUnion.mpr ⟨a, ?_⟩
        simp only [t', if_pos (hit n a y hy ha)]
        exact ha)
    have heq : (fun n => ∑' a, Metric.ediam (t' n a) ^ (((j-1:ℕ):ℝ≥0):ℝ)) = fun n => G n V := by
      funext n
      refine tsum_congr fun a => ?_
      simp only [t', g]
      by_cases hVa : V ∈ D n a
      · rw [if_pos hVa, indicator_of_mem hVa, NNReal.coe_natCast, ENNReal.rpow_natCast]
      · rw [if_neg hVa, indicator_of_notMem hVa, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hp]
    rw [heq, hlim.liminf_eq] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- A set of zero j-measure on one affine fiber meets almost every hyperplane
through the sample in a set of zero max(1,j-1)-measure. -/
theorem hyperplane_null (hk : 1 ≤ k) (hj : 1 ≤ j) (A : Mat k m) (x : Z k m) (S : Set (Z k m))
    (hS : ∀ y ∈ S, PA A y = PA A x) (h0 : Measure.hausdorffMeasure (j:ℝ≥0) S = 0) :
    ∀ᵐ V ∂frameLaw k, Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0)
      {y ∈ S | inner ℝ (normal hk V) (y.1-x.1) = 0} = 0 := by
  let N : ℕ → Set (Z k m) := fun i => {y ∈ S | 1/((i:ℝ)+1) ≤ ‖y.1-x.1‖}
  have hall : ∀ᵐ V ∂frameLaw k, ∀ i : ℕ, Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0)
      {y ∈ N i | inner ℝ (normal hk V) (y.1-x.1) = 0} = 0 :=
    ae_all_iff.mpr fun i => annulus_null hk hj x (N i) (by positivity) (fun _ hy => hy.2)
      (measure_mono_null (fun _ hy => hy.1) h0)
  have hp : (0:ℝ) < (((max 1 (j-1) : ℕ):ℝ≥0):ℝ) := by
    rw [NNReal.coe_natCast]
    exact_mod_cast (by omega : 0 < max 1 (j-1))
  have := Measure.noAtoms_hausdorff (Z k m) hp
  filter_upwards [hall] with V hV
  refine measure_mono_null (t := {x} ∪ ⋃ i, {y ∈ N i | inner ℝ (normal hk V) (y.1-x.1) = 0})
    ?_ (measure_union_null (measure_singleton x) (measure_iUnion_null hV))
  rintro y ⟨hy, hyV⟩
  by_cases h1 : y.1 = x.1
  · left
    have h2 := hS y hy
    simp only [PA, h1] at h2
    exact Prod.ext h1 (sub_left_injective h2)
  · right
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
    exact mem_iUnion.mpr ⟨i, ⟨hy, hi.le⟩, hyV⟩

end NullSections
