-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Common

/-!
# Section 3: Borel measurability and recurring-list trace sequence (`Sec3Recurrence`)

Proves:
1. `measurableSet_recurrence_chart`: the chart incidence set `R_chart` for `recurrenceSectionSet`
   is Borel measurable (by compactness of the section graph).
2. `sec3_extract_trace_sequence`: from the selected family `(ξ, σ)` on `R_chart`, extracts a
   sequence of scales `ℓ q = 2^{-N_q} → 0` and fiberwise restricted spatial kernels `σ_seq q ≤ σ`
   with subpower-inverse mass `Λ_q(univ) ≥ ℓ_q^{o(1)}` and trace integral
   `∫ T_0(μ_q) dΛ_q ≤ C_tr * (ℓ q)^δ` (`δ > 0`), inherited on every further restriction.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

private def sec3Chart {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) :
    Z k m ≃L[ℝ] E (m + k) :=
  (glueMK m k).trans (orthIso Q).toContinuousLinearEquiv

private theorem sec3_mem_section_iff {m k : ℕ}
    (K : Set (E (m + k)))
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (A : Mat k m) (x : Z k m) (y : E (m + k)) :
    y ∈ sectionAt K (rotate Q (graphSubspace A)).1 (sec3Chart Q x) ↔
      y ∈ K ∧ PA A ((sec3Chart Q).symm y) = PA A x := by
  constructor
  · rintro ⟨hy, v, hv, rfl⟩
    refine ⟨hy, ?_⟩
    change ∃ w : E (m + k),
      (∃ u : E k, glueMK m k (u, Matrix.toEuclideanLin A u) = w) ∧
        Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) w = v at hv
    obtain ⟨w, ⟨u, rfl⟩, rfl⟩ := hv
    change PA A ((sec3Chart Q).symm
      (sec3Chart Q x + sec3Chart Q (u, Matrix.toEuclideanLin A u))) = PA A x
    rw [← map_add, ContinuousLinearEquiv.symm_apply_apply]
    change x.2 + Matrix.toEuclideanLin A u -
      Matrix.toEuclideanLin A (x.1 + u) = x.2 - Matrix.toEuclideanLin A x.1
    rw [map_add]
    abel
  · rintro ⟨hy, heq⟩
    have hsub := chart_fiber_subset_sectionAt K univ Q A x
    refine hsub ⟨(sec3Chart Q).symm y, ⟨⟨mem_univ _, ?_⟩, heq⟩, ?_⟩
    · change sec3Chart Q ((sec3Chart Q).symm y) ∈ K
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
    · exact (sec3Chart Q).apply_symm_apply y

private theorem sec3_open_section_subset {m k : ℕ}
    (K : Set (E (m + k))) (hK : IsCompact K)
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (W : Set (E (m + k))) (hW : IsOpen W) :
    IsOpen {p : Mat k m × Z k m |
      sectionAt K (rotate Q (graphSubspace p.1)).1 (sec3Chart Q p.2) ⊆ W} := by
  let F : Set (E (m + k)) := K ∩ Wᶜ
  have hF : IsCompact F := hK.inter_right hW.isClosed_compl
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let bad : Set ((Mat k m × Z k m) × F) :=
    {z | PA z.1.1 ((sec3Chart Q).symm (z.2 : E (m + k))) = PA z.1.1 z.1.2}
  have hbad : IsClosed bad := by
    have hleft : Continuous (fun z : (Mat k m × Z k m) × F ↦
        PA z.1.1 ((sec3Chart Q).symm (z.2 : E (m + k)))) :=
      continuous_PA.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((sec3Chart Q).symm.continuous.comp
            (continuous_subtype_val.comp continuous_snd)))
    have hright : Continuous (fun z : (Mat k m × Z k m) × F ↦ PA z.1.1 z.1.2) :=
      continuous_PA.comp continuous_fst
    exact isClosed_eq hleft hright
  have hproj : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace bad hbad
  have heq :
      {p : Mat k m × Z k m |
        sectionAt K (rotate Q (graphSubspace p.1)).1 (sec3Chart Q p.2) ⊆ W} =
        (Prod.fst '' bad)ᶜ := by
    ext p
    constructor
    · intro hp
      rintro ⟨⟨p', y⟩, hb, hpp⟩
      change p' = p at hpp
      subst p'
      exact y.property.2
        (hp ((sec3_mem_section_iff K Q p.1 p.2 y).2 ⟨y.property.1, hb⟩))
    · intro hp y hy
      obtain ⟨hyK, hyPA⟩ := (sec3_mem_section_iff K Q p.1 p.2 y).1 hy
      by_contra hyW
      exact hp ⟨(p, ⟨y, hyK, hyW⟩), hyPA, rfl⟩
  rw [heq]
  exact hproj.isOpen_compl

private def sec3CoverEvent {m k : ℕ}
    (K : Set (E (m + k)))
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (a : ℝ) (L : List DepthInterval) : Set (Mat k m × Z k m) :=
  {p | HasOpenBallCover
    (sectionAt K (rotate Q (graphSubspace p.1)).1 (sec3Chart Q p.2)) a L}

private theorem sec3_open_cover_event {m k : ℕ}
    (K : Set (E (m + k))) (hK : IsCompact K)
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (a : ℝ) (L : List DepthInterval) :
    IsOpen (sec3CoverEvent K Q a L) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨n, c, d, hd, hc, hcost⟩ := hp
  let W := ⋃ j, Metric.ball (c j) (d j / 2)
  have hW : IsOpen W := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have ho := sec3_open_section_subset K hK Q W hW
  refine Filter.mem_of_superset (ho.mem_nhds hc) ?_
  intro p' hp'
  exact ⟨n, c, d, hd, hp', hcost⟩

private theorem sec3_measurable_forall {X I : Type*} [MeasurableSpace X] [Countable I]
    {P : I → Prop} {f : (i : I) → P i → X → Prop}
    (h : ∀ i hi, MeasurableSet {x | f i hi x}) :
    MeasurableSet {x | ∀ (i : I) (hi : P i), f i hi x} := by
  have heq : {x | ∀ (i : I) (hi : P i), f i hi x} =
      ⋂ i : {i // P i}, {x | f i.1 i.2 x} := by
    ext x
    simp [Subtype.forall]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ h i.1 i.2

private theorem sec3_measurable_exists_mem {X I : Type*} [MeasurableSpace X]
    {S : Set I} (hS : S.Countable) {f : I → X → Prop}
    (h : ∀ i ∈ S, MeasurableSet {x | f i x}) :
    MeasurableSet {x | ∃ i ∈ S, f i x} := by
  letI : Countable S := hS.to_subtype
  have heq : {x | ∃ i ∈ S, f i x} = ⋃ i : S, {x | f i.1 x} := by
    ext x
    simp [Subtype.exists]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ h i.1 i.2

private theorem sec3_measurable_matBox (k m : ℕ) (B : ℝ) :
    MeasurableSet (matBox k m B) := by
  unfold matBox
  rw [setOf_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [setOf_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  let e : Mat k m →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (isClosed_le e.continuous_of_finiteDimensional.abs continuous_const).measurableSet

/-- The chart incidence relation `R_chart` for `recurrenceSectionSet` is Borel measurable. -/
theorem measurableSet_recurrence_chart {m k : ℕ}
    (K : Set (E (m + k))) (hK : IsCompact K)
    (K' : Set (Z k m)) (hK' : IsCompact K')
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (B_chart : ℝ) {τ : ℝ} (coll : RecurrenceCollection τ) :
    MeasurableSet {p : Mat k m × Z k m |
      p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
      Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k p.2) ∈
        recurrenceSectionSet K τ coll (rotate Q (graphSubspace p.1)).1} := by
  change MeasurableSet {p : Mat k m × Z k m |
    p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧ sec3Chart Q p.2 ∈ K ∧
      ∀ (a : ℚ) (ha : τ < (a : ℝ)) (i : ℕ) (hi : 1 ≤ i),
        ∃ pres ∈ (coll a ha i hi).1, ∀ M : ℕ, ∃ N ≥ max M pres.N₀,
          ∃ L ∈ pres.lists N, p ∈ sec3CoverEvent K Q (a : ℝ) L}
  rw [setOf_and]
  refine ((sec3_measurable_matBox k m B_chart).preimage measurable_fst).inter ?_
  rw [setOf_and]
  refine (hK'.isClosed.measurableSet.preimage measurable_snd).inter ?_
  rw [setOf_and]
  refine (hK.isClosed.measurableSet.preimage
    ((sec3Chart Q).continuous.measurable.comp measurable_snd)).inter ?_
  refine sec3_measurable_forall (P := fun a : ℚ ↦ τ < (a : ℝ)) ?_
  intro a ha
  refine sec3_measurable_forall (P := fun i : ℕ ↦ 1 ≤ i) ?_
  intro i hi
  refine sec3_measurable_exists_mem (coll a ha i hi).2 ?_
  intro pres hpres
  rw [setOf_forall]
  refine MeasurableSet.iInter fun M ↦ ?_
  refine sec3_measurable_exists_mem
    (S := {N : ℕ | max M pres.N₀ ≤ N}) (Set.to_countable _) ?_
  intro N hN
  refine sec3_measurable_exists_mem (I := List DepthInterval)
    (S := (pres.lists N : Set (List DepthInterval)))
    (pres.lists N).finite_toSet.countable ?_
  intro L hL
  exact (sec3_open_cover_event K hK Q (a : ℝ) L).measurableSet

private def sec3Scale (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

private theorem sec3_scale_real (n : ℕ) :
    sec3Scale n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [sec3Scale, ← Real.rpow_intCast]
  simp

private theorem sec3_scale_bounds (n : ℕ) :
    0 < sec3Scale n ∧ sec3Scale n ≤ 1 := by
  rw [sec3_scale_real]
  constructor
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)

private theorem sec3_scale_rpow (n : ℕ) (a : ℝ) :
    (sec3Scale n) ^ a = (2 : ℝ) ^ (-(n : ℝ) * a) := by
  rw [sec3_scale_real, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private theorem sec3_scale_geometric (n : ℕ) (a : ℝ) :
    (sec3Scale n) ^ a = ((2 : ℝ) ^ (-a)) ^ n := by
  rw [sec3_scale_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private theorem sec3_scale_pow_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ (sec3Scale n) ^ a) atTop (𝓝 0) := by
  have h : (2 : ℝ) ^ (-a) < 1 := by
    calc
      _ < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  simp_rw [sec3_scale_geometric]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h

private theorem sec3_scale_tendsto :
    Tendsto sec3Scale atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using sec3_scale_pow_tendsto (a := 1) zero_lt_one

private theorem sec3_finite_union_bound {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset I) (f : I → Set X) (b : ℝ)
    (h : ∀ i ∈ S, μ (f i) ≤ ENNReal.ofReal b) :
    μ (⋃ i ∈ S, f i) ≤ ENNReal.ofReal ((S.card : ℝ) * b) := by
  calc
    _ ≤ ∑ i ∈ S, μ (f i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ S, ENNReal.ofReal b := Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem sec3_ae_avoid {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℕ → Set X) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, μ (A n) ≤ ENNReal.ofReal ((sec3Scale n) ^ a)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n := by
  let r := (2 : ℝ) ^ (-a)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := by
    calc
      r < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hsum : Summable (fun j : ℕ ↦ r ^ j) :=
    summable_geometric_of_lt_one hr0 hr1
  let C := ∑' j : ℕ, r ^ j
  have ht' : Tendsto (fun n : ℕ ↦ r ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r ^ n * C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [eventually_ge_atTop n₀] with n hn
  calc
    μ {x | ¬ ∀ᶠ j in atTop, x ∉ A j}
        ≤ μ (⋃ j : ℕ, A (n + j)) := by
          apply measure_mono
          intro x hx
          by_contra hx'
          apply hx
          filter_upwards [eventually_ge_atTop n] with j hj
          intro hmem
          exact hx' (mem_iUnion.mpr ⟨j - n, by rwa [Nat.add_sub_of_le hj]⟩)
    _ ≤ ∑' j : ℕ, μ (A (n + j)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (r ^ n * r ^ j) := by
          refine ENNReal.tsum_le_tsum fun j ↦ ?_
          have hj := hn₀ (n + j) (by omega)
          rw [sec3_scale_geometric, pow_add] at hj
          exact hj
    _ = ENNReal.ofReal (r ^ n * C) := by
          unfold C
          rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
            (hsum.mul_left _)]

private def sec3Unsigned {m k : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (s ε : ℝ)
    (j : ℕ) (p : Mat k m × Z k m) : Prop :=
  ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
    ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
      (sec3Scale j) ^ (s + (m : ℝ) - ε)

private theorem sec3_measurable_unsigned {m k : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (s ε : ℝ) (j : ℕ) :
    MeasurableSet {p | sec3Unsigned ξ σ s ε j p} := by
  let X := Mat k m × Z k m
  let f : X → ((Fin k → ℤ) × (Fin m → ℤ)) := fun p ↦ spatialCell j p.2
  let g : X → (Fin m → ℤ) := fun p ↦ outputCell j (PA p.1 p.2)
  have hf : Measurable f := (measurable_spatialCell j).comp measurable_snd
  have hg : Measurable g := (measurable_outputCell j).comp continuous_PA.measurable
  let V : ((Fin k → ℤ) × (Fin m → ℤ)) → (Fin m → ℤ) → Set X :=
    fun q r ↦ {p | f p = q} ∩ {p | g p = r} ∩
      {p | ((ξ.bind σ) (spatialCube j q)).toReal *
        ((pushPAKernel σ p.1) (outputCube j r)).toReal ≤
          (sec3Scale j) ^ (s + (m : ℝ) - ε)}
  have heq : {p | sec3Unsigned ξ σ s ε j p} = ⋃ q, ⋃ r, V q r := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨f p, mem_iUnion.mpr ⟨g p, ⟨⟨rfl, rfl⟩, hp⟩⟩⟩
    · intro hp
      obtain ⟨q, hp⟩ := mem_iUnion.mp hp
      obtain ⟨r, hp⟩ := mem_iUnion.mp hp
      rcases hp with ⟨⟨hq, hr⟩, h⟩
      change f p = q at hq
      change g p = r at hr
      subst q
      subst r
      exact h
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun r ↦ ?_
  have hv : Measurable (fun p : X ↦
      ((pushPAKernel σ p.1) (outputCube j r)).toReal) :=
    (((pushPAKernel σ).measurable_coe (measurableSet_outputCube j r)).comp
      measurable_fst).ennreal_toReal
  exact ((hf (measurableSet_singleton q)).inter
    (hg (measurableSet_singleton r))).inter
      (measurableSet_le (measurable_const.mul hv) measurable_const)

private theorem sec3_choose_list {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hpos : 0 < μ univ) (hfin : μ univ < ⊤)
    {i : ℕ} (hi : 1 ≤ i)
    (S : Set (Prescription i)) (hS : S.Countable)
    (F : List DepthInterval → Set X) (G : ℕ → Set X)
    (hrec : ∀ᵐ x ∂μ, ∃ pres ∈ S, ∀ M : ℕ, ∃ N ≥ max M pres.N₀,
      ∃ L ∈ pres.lists N, x ∈ F L)
    (hG : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n)
    (M : ℕ) :
    ∃ N ≥ M, ∃ L : List DepthInterval, ValidDepthList N i L ∧
      (sec3Scale N) ^ (2 / (i : ℝ)) ≤ (μ (G N ∩ F L)).toReal := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  letI : Countable S := hS.to_subtype
  let A : S → ℕ → Set X :=
    fun pres N ↦ ⋃ L ∈ pres.val.lists N, G N ∩ F L
  by_contra hnone
  have havoid : ∀ pres : S, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A pres n := by
    intro pres
    apply sec3_ae_avoid μ (A pres) (a := 1 / (i : ℝ)) (by positivity)
    filter_upwards [eventually_ge_atTop (max M pres.val.N₀)] with n hn
    have hnM := (max_le_iff.mp hn).1
    have hn₀ := (max_le_iff.mp hn).2
    have hsmall : ∀ L ∈ pres.val.lists n,
        μ (G n ∩ F L) ≤ ENNReal.ofReal ((sec3Scale n) ^ (2 / (i : ℝ))) := by
      intro L hL
      have hlt : (μ (G n ∩ F L)).toReal < (sec3Scale n) ^ (2 / (i : ℝ)) :=
        lt_of_not_ge fun hle ↦
          hnone ⟨n, hnM, L, pres.val.valid n hn₀ L hL, hle⟩
      have hne : μ (G n ∩ F L) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hfin).ne
      exact (ENNReal.ofReal_toReal hne).symm.le.trans (ENNReal.ofReal_le_ofReal hlt.le)
    calc
      μ (A pres n) ≤ ENNReal.ofReal (((pres.val.lists n).card : ℝ) *
          (sec3Scale n) ^ (2 / (i : ℝ))) :=
        sec3_finite_union_bound μ (pres.val.lists n) (fun L ↦ G n ∩ F L) _ hsmall
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / (i : ℝ)) *
          (sec3Scale n) ^ (2 / (i : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (pres.val.card_le n hn₀)
          (Real.rpow_nonneg (sec3_scale_bounds n).1.le _)
      _ = ENNReal.ofReal ((sec3Scale n) ^ (1 / (i : ℝ))) := by
        rw [sec3_scale_rpow, sec3_scale_rpow,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring
  have hall : ∀ᵐ x ∂μ, ∀ pres : S, ∀ᶠ n in atTop, x ∉ A pres n :=
    ae_all_iff.mpr havoid
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hrec, hG, hall] with x hx hxG hxa
    obtain ⟨pres, hpres, hp⟩ := hx
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hxG.and (hxa ⟨pres, hpres⟩))
    obtain ⟨n, hn, L, hL, hxL⟩ := hp n₀
    obtain ⟨hxGn, hxnot⟩ := hn₀ n ((max_le_iff.mp hn).1)
    exact hxnot (mem_iUnion.mpr ⟨L, mem_iUnion.mpr ⟨hL, hxGn, hxL⟩⟩)
  rw [ae_iff] at hfalse
  exact hpos.ne' (by simpa using hfalse)

private def sec3Depths (L : List DepthInterval) (D : Finset ℕ) : Prop :=
  ∀ iv ∈ L, ∀ j : ℕ, iv.a ≤ j → j ≤ iv.b →
    ∃ d ∈ D, d ≤ j ∧ j ≤ 2 * d

private theorem sec3_split_interval (N : ℕ) (hN : 1 ≤ N)
    (iv : DepthInterval) (ha : N ≤ iv.a) (hab : iv.a ≤ iv.b) :
    ∃ D : Finset ℕ, (∀ d ∈ D, N ≤ d) ∧
      ((D.card : ℝ) ≤ 1 + Real.logb 2 ((iv.b : ℝ) / (iv.a : ℝ))) ∧
      ∀ j : ℕ, iv.a ≤ j → j ≤ iv.b → ∃ d ∈ D, d ≤ j ∧ j ≤ 2 * d := by
  have ha0 : 0 < iv.a := by omega
  have haR : (0 : ℝ) < iv.a := by exact_mod_cast ha0
  let t := Nat.log 2 (iv.b / iv.a)
  let D := (Finset.range (t + 1)).image (fun r ↦ 2 ^ r * iv.a)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact ha.trans (by
      calc
        iv.a = 1 * iv.a := (one_mul _).symm
        _ ≤ 2 ^ r * iv.a := Nat.mul_le_mul_right _ (Nat.one_le_pow r 2 (by decide)))
  · have hbdiv : 0 < iv.b / iv.a := Nat.div_pos hab ha0
    have hpow : 2 ^ t * iv.a ≤ iv.b :=
      (Nat.le_div_iff_mul_le ha0).mp (Nat.pow_log_le_self 2 hbdiv.ne')
    have hlog : (t : ℝ) ≤ Real.logb 2 ((iv.b : ℝ) / (iv.a : ℝ)) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
        ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ haR]
      exact_mod_cast hpow
    have hcard : D.card ≤ t + 1 := by
      exact Finset.card_image_le.trans (by simp)
    calc
      (D.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by push_cast; linarith
  · intro j haj hjb
    let r := Nat.log 2 (j / iv.a)
    have hjdiv : 0 < j / iv.a := Nat.div_pos haj ha0
    have hrt : r ≤ t := Nat.log_mono_right (Nat.div_le_div_right hjb)
    refine ⟨2 ^ r * iv.a, Finset.mem_image.mpr
      ⟨r, Finset.mem_range.mpr (by omega), rfl⟩, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le ha0).mp (Nat.pow_log_le_self 2 hjdiv.ne')
    · have hlt : j / iv.a < 2 ^ (r + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hj := (Nat.div_lt_iff_lt_mul ha0).mp hlt
      calc
        j ≤ 2 ^ (r + 1) * iv.a := hj.le
        _ = 2 * (2 ^ r * iv.a) := by rw [pow_succ]; ring

private theorem sec3_split_list_aux (N : ℕ) (hN : 1 ≤ N)
    (L : List DepthInterval) (hL : ∀ iv ∈ L, N ≤ iv.a ∧ iv.a ≤ iv.b) :
    ∃ D : Finset ℕ, (∀ d ∈ D, N ≤ d) ∧
      (D.card : ℝ) ≤
        (L.map fun iv ↦ 1 + Real.logb 2 ((iv.b : ℝ) / (iv.a : ℝ))).sum ∧
      sec3Depths L D := by
  induction L with
  | nil =>
      refine ⟨∅, by simp, by simp, ?_⟩
      simp [sec3Depths]
  | cons iv L ih =>
      obtain ⟨ha, hab⟩ := hL iv (by simp)
      obtain ⟨D₁, hD₁, hc₁, hcov₁⟩ := sec3_split_interval N hN iv ha hab
      obtain ⟨D₂, hD₂, hc₂, hcov₂⟩ :=
        ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))
      refine ⟨D₁ ∪ D₂, ?_, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · exact hD₁ d hd
        · exact hD₂ d hd
      · simp only [List.map_cons, List.sum_cons]
        calc
          ((D₁ ∪ D₂).card : ℝ) ≤ (D₁.card : ℝ) + D₂.card := by
            exact_mod_cast Finset.card_union_le D₁ D₂
          _ ≤ _ := add_le_add hc₁ hc₂
      · intro v hv j hj hj'
        rcases List.mem_cons.mp hv with rfl | hv
        · obtain ⟨d, hd, h₁, h₂⟩ := hcov₁ j hj hj'
          exact ⟨d, Finset.mem_union_left _ hd, h₁, h₂⟩
        · obtain ⟨d, hd, h₁, h₂⟩ := hcov₂ v hv j hj hj'
          exact ⟨d, Finset.mem_union_right _ hd, h₁, h₂⟩

private theorem sec3_split_list {N i : ℕ} (hN : 1 ≤ N)
    (L : List DepthInterval) (hL : ValidDepthList N i L) :
    ∃ D : Finset ℕ, (∀ d ∈ D, N ≤ d) ∧
      (D.card : ℝ) ≤ (N : ℝ) / (i : ℝ) ∧ sec3Depths L D := by
  obtain ⟨D, hD, hc, hcov⟩ := sec3_split_list_aux N hN L hL.1
  exact ⟨D, hD, hc.trans hL.2, hcov⟩

private theorem sec3_zero_of_box_lt {k m : ℕ}
    {K : Set (Z k m)} {s d C : ℝ} (hbox : BoxCount K d) (hds : d < s)
    {ρ : Measure (Z k m)} (hsupp : ρ Kᶜ = 0) (hball : AllScaleBallBound ρ s C) :
    ρ univ = 0 := by
  obtain ⟨B, hB⟩ := hbox
  let R : ℝ := 1 + Real.sqrt (max k m)
  have hR : 0 < R := by unfold R; positivity
  have hdiam : Real.sqrt (max k m) ≤ R := by unfold R; linarith
  have ht : Tendsto (fun j ↦ R * sec3Scale j) atTop (𝓝 0) := by
    simpa only [mul_zero] using sec3_scale_tendsto.const_mul R
  have ht' : Tendsto (fun j ↦ ENNReal.ofReal
      ((B * (max C 0 * R ^ s)) * (sec3Scale j) ^ (s - d))) atTop (𝓝 0) := by
    have ht₁ := (sec3_scale_pow_tendsto (sub_pos.mpr hds)).const_mul
      (B * (max C 0 * R ^ s))
    rw [mul_zero] at ht₁
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht₁
  refine le_antisymm (ge_of_tendsto ht' ?_) bot_le
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hj0 := (sec3_scale_bounds j).1
  have hj1 : R * sec3Scale j ≤ 1 := le_of_lt hj
  let S := (hB j).1.toFinset
  have hS : (↑S : Set _) = spatialCell j '' K := Set.Finite.coe_toFinset _
  have hcard : (S.card : ℝ) ≤ B * (2 : ℝ) ^ ((j : ℝ) * d) := by
    have h := (hB j).2
    rw [← hS, Set.ncard_coe_finset] at h
    exact h
  have hcube : ∀ q ∈ S,
      ρ (spatialCube j q) ≤ ENNReal.ofReal (max C 0 * (R * sec3Scale j) ^ s) := by
    intro q hq
    have hq' : q ∈ spatialCell j '' K := by
      rw [← hS]
      exact hq
    obtain ⟨x, hx, rfl⟩ := hq'
    have hsub : spatialCube j (spatialCell j x) ⊆
        Metric.closedBall x (R * sec3Scale j) := by
      intro y hy
      rw [Metric.mem_closedBall]
      exact (spatialCube_dist_le hy (show x ∈ spatialCube j (spatialCell j x) from rfl)).trans
        (mul_le_mul_of_nonneg_right hdiam hj0.le)
    refine (measure_mono hsub).trans ?_
    refine (hball _ (mul_pos hR hj0) hj1 x).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  have hcover : K ⊆ ⋃ q ∈ S, spatialCube j q := by
    intro x hx
    have hmem : spatialCell j x ∈ S := by
      change spatialCell j x ∈ (↑S : Set _)
      rw [hS]
      exact ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨spatialCell j x, mem_iUnion.mpr ⟨hmem, rfl⟩⟩
  calc
    ρ univ = ρ (K ∪ Kᶜ) := by rw [union_compl_self]
    _ ≤ ρ K + ρ Kᶜ := measure_union_le _ _
    _ = ρ K := by rw [hsupp, add_zero]
    _ ≤ ρ (⋃ q ∈ S, spatialCube j q) := measure_mono hcover
    _ ≤ ENNReal.ofReal ((S.card : ℝ) * (max C 0 * (R * sec3Scale j) ^ s)) :=
      sec3_finite_union_bound ρ S (spatialCube j) _ hcube
    _ ≤ ENNReal.ofReal ((B * (2 : ℝ) ^ ((j : ℝ) * d)) *
        (max C 0 * (R * sec3Scale j) ^ s)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
    _ = _ := by
      rw [Real.mul_rpow hR.le hj0.le]
      have he :
          (2 : ℝ) ^ ((j : ℝ) * d) * (sec3Scale j) ^ s =
            (sec3Scale j) ^ (s - d) := by
        rw [sec3_scale_rpow, sec3_scale_rpow,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      rw [← he]
      congr 1
      ring

private theorem sec3_source_dim_le {k m : ℕ} {s d C : ℝ}
    {K : Set (Z k m)} (hbox : BoxCount K d)
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (hpos : 0 < jointSpatialMeasure ξ σ univ)
    (hσ : ∀ᵐ A ∂ξ, σ A Kᶜ = 0 ∧ AllScaleBallBound (σ A) s C) :
    s ≤ d := by
  by_contra! h
  apply hpos.ne'
  rw [jointSpatialMeasure_apply ξ σ MeasurableSet.univ]
  calc
    _ = ∫⁻ _A : Mat k m, (0 : ℝ≥0∞) ∂ξ := by
      apply lintegral_congr_ae
      filter_upwards [hσ] with A hA
      rw [preimage_univ]
      exact sec3_zero_of_box_lt hbox h hA.1 hA.2
    _ = 0 := by simp

private def sec3BlockBound {k m : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (s ε C : ℝ) (L d : ℕ) (G : Set (Mat k m × Z k m)) : Prop :=
  ∀ (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F), F ⊆ G →
    let σ' := restrictSpatialKernel σ F hF
    ∃ U V : ℕ → ℝ, ∀ j, d ≤ j → j ≤ L * d →
      0 ≤ U j ∧ 0 ≤ V j ∧
      (∀ x, (ξ.bind σ') (Metric.closedBall x (sec3Scale j)) ≤ ENNReal.ofReal (U j)) ∧
      (∀ᵐ A ∂ξ, ∀ u, pushPAKernel σ' A (Metric.closedBall u (sec3Scale j)) ≤
        ENNReal.ofReal (V j)) ∧
      U j * V j ≤ C * (sec3Scale j) ^ (s + (m : ℝ) - ε)

private theorem sec3_block_mono {k m : ℕ}
    {ξ : Measure (Mat k m)} {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)}
    [ProbabilityTheory.IsSFiniteKernel σ]
    {s ε C : ℝ} {L d : ℕ} {G G' : Set (Mat k m × Z k m)}
    (h : sec3BlockBound ξ σ s ε C L d G) (hsub : G' ⊆ G) :
    sec3BlockBound ξ σ s ε C L d G' := by
  intro F hF hFG
  exact h F hF (hFG.trans hsub)

private theorem sec3_bin_aux {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hfin : μ univ < ⊤)
    (q v : X → ℝ) (hq : Measurable q)
    (B W r : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W) (hr : 0 < r)
    (n : ℕ) :
    ∀ A : ℝ, 0 < A → A * r ^ n * B ≤ W →
    ∀ G : Set X, MeasurableSet G →
      (∀ p ∈ G, q p ≤ A ∧ v p ≤ B ∧ 0 ≤ v p ∧ q p * v p ≤ W * r) →
      ∃ F : Set X, MeasurableSet F ∧ F ⊆ G ∧
        (μ G).toReal ≤ (2 : ℝ) ^ n * (μ F).toReal ∧
        ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ U * V ≤ W ∧
          ∀ p ∈ F, q p ≤ U ∧ v p ≤ V := by
  induction n with
  | zero =>
      intro A hA hsmall G hG hgood
      simp only [pow_zero, mul_one] at hsmall
      exact ⟨G, hG, Subset.rfl, by simp, A, B, hA.le, hB, hsmall,
        fun p hp ↦ ⟨(hgood p hp).1, (hgood p hp).2.1⟩⟩
  | succ n ih =>
      intro A hA hsmall G hG hgood
      let S := {p | q p ≤ A * r}
      have hS : MeasurableSet S := measurableSet_le hq measurable_const
      have hsplit : (μ G).toReal ≤ (μ (G ∩ S)).toReal + (μ (G ∩ Sᶜ)).toReal := by
        have h₁ := (lt_of_le_of_lt
          (measure_mono (subset_univ (G ∩ S)) : μ (G ∩ S) ≤ μ univ) hfin).ne
        have h₂ := (lt_of_le_of_lt
          (measure_mono (subset_univ (G ∩ Sᶜ)) : μ (G ∩ Sᶜ) ≤ μ univ) hfin).ne
        rw [← ENNReal.toReal_add h₁ h₂]
        apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
        calc
          μ G = μ ((G ∩ S) ∪ (G ∩ Sᶜ)) := by
            rw [← inter_union_distrib_left, union_compl_self, inter_univ]
          _ ≤ _ := measure_union_le _ _
      by_cases h : (μ (G ∩ Sᶜ)).toReal ≤ (μ (G ∩ S)).toReal
      · have hsmall' : A * r * r ^ n * B ≤ W := by
          rw [pow_succ] at hsmall
          convert hsmall using 1
          ring
        obtain ⟨F, hF, hsub, hmass, hUV⟩ :=
          ih (A * r) (mul_pos hA hr) hsmall' (G ∩ S) (hG.inter hS)
            (fun p hp ↦ ⟨hp.2, (hgood p hp.1).2⟩)
        refine ⟨F, hF, hsub.trans inter_subset_left, ?_, hUV⟩
        rw [pow_succ]
        linarith
      · refine ⟨G ∩ Sᶜ, hG.inter hS.compl, inter_subset_left, ?_,
          A, W / A, hA.le, div_nonneg hW hA.le, ?_, ?_⟩
        · have hp : (2 : ℝ) ≤ 2 ^ (n + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (show 1 ≤ n + 1 by omega)
          have hm := mul_le_mul_of_nonneg_right hp
            (ENNReal.toReal_nonneg : 0 ≤ (μ (G ∩ Sᶜ)).toReal)
          linarith
        · rw [mul_div_cancel₀ _ hA.ne']
        · intro p hp
          obtain ⟨hpq, _, hpv, hpw⟩ := hgood p hp.1
          have hlt : A * r < q p := lt_of_not_ge hp.2
          refine ⟨hpq, (le_div_iff₀ hA).mpr ?_⟩
          apply le_of_mul_le_mul_right _ hr
          calc
            v p * A * r = A * r * v p := by ring
            _ ≤ q p * v p := mul_le_mul_of_nonneg_right hlt.le hpv
            _ ≤ W * r := hpw

private theorem sec3_many_bins {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hfin : μ univ < ⊤)
    (q v : ℕ → X → ℝ) (hq : ∀ j, Measurable (q j))
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (W r : ℕ → ℝ) (n : ℕ)
    (G : Set X) (hG : MeasurableSet G) (T : Finset ℕ)
    (hr : ∀ j ∈ T, 0 < r j ∧ 0 ≤ W j ∧ A * r j ^ n * B ≤ W j)
    (hgood : ∀ j ∈ T, ∀ p ∈ G,
      q j p ≤ A ∧ v j p ≤ B ∧ 0 ≤ v j p ∧ q j p * v j p ≤ W j * r j) :
    ∃ F : Set X, MeasurableSet F ∧ F ⊆ G ∧
      (μ G).toReal ≤ ((2 : ℝ) ^ n) ^ T.card * (μ F).toReal ∧
      ∀ j ∈ T, ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ U * V ≤ W j ∧
        ∀ p ∈ F, q j p ≤ U ∧ v j p ≤ V := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨G, hG, Subset.rfl, by simp, by simp⟩
  | @insert j T hj ih =>
      obtain ⟨F, hF, hFG, hmass, hbins⟩ :=
        ih (fun t ht ↦ hr t (Finset.mem_insert_of_mem ht))
          (fun t ht ↦ hgood t (Finset.mem_insert_of_mem ht))
      obtain ⟨hrj, hWj, hsmall⟩ := hr j (Finset.mem_insert_self _ _)
      obtain ⟨F', hF', hsub, hmass', hbin⟩ :=
        sec3_bin_aux μ hfin (q j) (v j) (hq j) B (W j) (r j) hB hWj hrj n
          A hA hsmall F hF
          (fun p hp ↦ hgood j (Finset.mem_insert_self _ _) p (hFG hp))
      refine ⟨F', hF', hsub.trans hFG, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, pow_succ, mul_assoc]
        exact hmass.trans (mul_le_mul_of_nonneg_left hmass' (by positivity))
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hbin
        · obtain ⟨U, V, hU, hV, hUV, hpt⟩ := hbins t ht
          exact ⟨U, V, hU, hV, hUV, fun p hp ↦ hpt p (hsub hp)⟩

private theorem sec3_mesh {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (L : ℕ) :
    ∃ H : ℕ, ∀ d : ℕ, ∃ T : Finset ℕ,
      T.card ≤ L * H + 1 ∧ (∀ t ∈ T, d ≤ t) ∧
      ∀ j : ℕ, d ≤ j → j ≤ L * d →
        ∃ t ∈ T, t ≤ j ∧
          (sec3Scale t) ^ (D - ε / 2) ≤ (sec3Scale j) ^ (D - ε) := by
  obtain ⟨H, hH⟩ := exists_nat_gt (D / (ε / 2))
  have hH0 : 0 < H := by
    exact_mod_cast (show (0 : ℝ) < H from (by positivity : 0 < D / (ε / 2)).trans hH)
  have hH' := (div_lt_iff₀ (half_pos hε)).mp hH
  refine ⟨H, fun d ↦ ?_⟩
  let w := d / H + 1
  have hw : 0 < w := Nat.succ_pos _
  let T := (Finset.range (L * H + 1)).image (fun n ↦ d + n * w)
  refine ⟨T, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro t ht
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  · intro j hdj hj
    let n := (j - d) / w
    let t := d + n * w
    have hn : n * w ≤ j - d := Nat.div_mul_le_self _ _
    have hn' : j - d < (n + 1) * w :=
      (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
    have hdw : d ≤ w * H :=
      ((Nat.div_lt_iff_lt_mul hH0).mp (Nat.lt_succ_self (d / H))).le
    have hnL : n ≤ L * H := by
      apply Nat.le_of_mul_le_mul_right _ hw
      calc
        n * w ≤ j - d := hn
        _ ≤ L * d := by omega
        _ ≤ L * (w * H) := Nat.mul_le_mul_left _ hdw
        _ = L * H * w := by ring
    have htj : t ≤ j := by unfold t; omega
    have hjt : j ≤ t + d / H := by
      rw [Nat.add_mul, one_mul] at hn'
      unfold t
      unfold w at *
      omega
    refine ⟨t, Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (by omega), rfl⟩, htj, ?_⟩
    have hdiff : (j : ℝ) - t ≤ ((d / H : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add']
      exact_mod_cast hjt
    have hdiv : ((d / H : ℕ) : ℝ) * H ≤ d := by
      exact_mod_cast Nat.div_mul_le_self d H
    have hcost : ((j : ℝ) - t) * D ≤ (d : ℝ) * (ε / 2) := by
      calc
        _ ≤ ((d / H : ℕ) : ℝ) * D := mul_le_mul_of_nonneg_right hdiff hD.le
        _ ≤ ((d / H : ℕ) : ℝ) * (H * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hH'.le (Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hdiv (half_pos hε).le
    have htj' : (t : ℝ) ≤ j := by exact_mod_cast htj
    have hdj' : (d : ℝ) ≤ j := by exact_mod_cast hdj
    rw [sec3_scale_rpow, sec3_scale_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [hcost, mul_le_mul_of_nonneg_right htj' hε.le,
      mul_le_mul_of_nonneg_right hdj' hε.le]

private theorem sec3_unit_cell {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {ρ : Measure X} {D C : ℝ} (h : AllScaleBallBound ρ D C)
    (x : X) (S : Set X) (hs : ∀ y ∈ S, dist y x ≤ 1) :
    ρ S ≠ ⊤ ∧ (ρ S).toReal ≤ 1 + |C| := by
  have h₁ := h 1 zero_lt_one le_rfl x
  rw [Real.one_rpow, mul_one] at h₁
  have hb : ρ S ≤ ENNReal.ofReal (1 + |C|) :=
    (measure_mono (show S ⊆ Metric.closedBall x 1 from
      fun y hy ↦ Metric.mem_closedBall.mpr (hs y hy))).trans
      (h₁.trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self C])))
  exact ⟨(lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
      (ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + |C|)).le⟩

private theorem sec3_restricted_cubes {k m : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F)
    (t : ℕ) (U V : ℝ)
    (hq : ∀ p ∈ F, (ξ.bind σ) (spatialCube t (spatialCell t p.2)) ≤ ENNReal.ofReal U)
    (hv : ∀ᵐ A ∂ξ, ∀ x, (A, x) ∈ F →
      pushPAKernel σ A (outputCube t (outputCell t (PA A x))) ≤ ENNReal.ofReal V) :
    let σ' := restrictSpatialKernel σ F hF
    (∀ q, (ξ.bind σ') (spatialCube t q) ≤ ENNReal.ofReal U) ∧
    (∀ᵐ A ∂ξ, ∀ q, pushPAKernel σ' A (outputCube t q) ≤ ENNReal.ofReal V) := by
  let σ' := restrictSpatialKernel σ F hF
  constructor
  · intro q
    by_cases h : ∃ p ∈ F, spatialCell t p.2 = q
    · obtain ⟨p, hp, rfl⟩ := h
      exact (bind_restrictSpatialKernel_le ξ σ F hF _).trans (hq p hp)
    · have hz : ∀ A, σ' A (spatialCube t q) = 0 := by
        intro A
        change (σ A).restrict (Prod.mk A ⁻¹' F) (spatialCube t q) = 0
        rw [Measure.restrict_apply (measurableSet_spatialCube t q)]
        have he : spatialCube t q ∩ Prod.mk A ⁻¹' F = ∅ := by
          ext x
          exact iff_false_intro fun hx ↦ h ⟨(A, x), hx.2, hx.1⟩
        rw [he, measure_empty]
      change (ξ.bind σ') (spatialCube t q) ≤ _
      rw [Measure.bind_apply (measurableSet_spatialCube t q) σ'.measurable.aemeasurable]
      simp_rw [hz]
      simp
  · filter_upwards [hv] with A hA
    intro q
    by_cases h : ∃ x, (A, x) ∈ F ∧ outputCell t (PA A x) = q
    · obtain ⟨x, hx, rfl⟩ := h
      exact (pushPAKernel_restrictSpatialKernel_le σ F hF A _).trans (hA x hx)
    · have hPA : Measurable (PA A) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      change ((σ A).restrict (Prod.mk A ⁻¹' F)).map (PA A) (outputCube t q) ≤ _
      rw [Measure.map_apply hPA (measurableSet_outputCube t q),
        Measure.restrict_apply (hPA (measurableSet_outputCube t q))]
      have he : PA A ⁻¹' outputCube t q ∩ Prod.mk A ⁻¹' F = ∅ := by
        ext x
        exact iff_false_intro fun hx ↦ h ⟨x, hx.2, hx.1⟩
      rw [he, measure_empty]
      exact bot_le

set_option maxHeartbeats 1600000 in
private theorem sec3_select_one_block {k m : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {s b C_μ C_ν ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hεs : ε < s)
    (L : ℕ) (hL : 1 ≤ L)
    (hfin : jointSpatialMeasure ξ σ univ < ⊤)
    (hμ : AllScaleBallBound (ξ.bind σ) s C_μ)
    (hν : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) b C_ν) :
    ∃ (J n₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ d ≥ n₀, ∀ G : Set (Mat k m × Z k m), MeasurableSet G →
        (∀ p ∈ G, ∀ j ≥ d, sec3Unsigned ξ σ s (ε / 4) j p) →
        ∃ F : Set (Mat k m × Z k m), MeasurableSet F ∧ F ⊆ G ∧
          (jointSpatialMeasure ξ σ G).toReal ≤
            (2 : ℝ) ^ J * (jointSpatialMeasure ξ σ F).toReal ∧
          sec3BlockBound ξ σ s ε C L d F := by
  classical
  let A := 1 + |C_μ|
  let B := 1 + |C_ν|
  let D := s + (m : ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hAB : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le
    (by unfold A; linarith [abs_nonneg C_μ])
    (by unfold B; linarith [abs_nonneg C_ν])
  obtain ⟨H, hmesh⟩ := sec3_mesh hD hε L
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (ε / 4))
  have hn' := (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hn
  obtain ⟨Cs, hCs, hsball⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨Co, hCo, hoball⟩ := ballBound_of_outputCube_bound (m := m)
  have ht₁ : Tendsto (fun j ↦ Real.sqrt (max k m) * sec3Scale j) atTop (𝓝 0) := by
    simpa only [mul_zero] using sec3_scale_tendsto.const_mul (Real.sqrt (max k m))
  have ht₂ : Tendsto (fun j ↦ Real.sqrt m * sec3Scale j) atTop (𝓝 0) := by
    simpa only [mul_zero] using sec3_scale_tendsto.const_mul (Real.sqrt m)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((ht₁.eventually (gt_mem_nhds zero_lt_one)).and
      (ht₂.eventually (gt_mem_nhds zero_lt_one)))
  let q : ℕ → Mat k m × Z k m → ℝ :=
    fun j p ↦ ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal
  let v : ℕ → Mat k m × Z k m → ℝ :=
    fun j p ↦ min ((pushPAKernel σ p.1)
      (outputCube j (outputCell j (PA p.1 p.2)))).toReal B
  let W := fun j ↦ A * B * (sec3Scale j) ^ (D - ε / 2)
  let r := fun j ↦ (sec3Scale j) ^ (ε / 4)
  have hq : ∀ j, Measurable (q j) := by
    intro j
    exact (measurable_of_countable
      (fun i ↦ ((ξ.bind σ) (spatialCube j i)).toReal)).comp
        ((measurable_spatialCell j).comp measurable_snd)
  have hsp : ∀ j ≥ n₀, ∀ x : Z k m,
      (ξ.bind σ) (spatialCube j (spatialCell j x)) ≠ ⊤ ∧
      ((ξ.bind σ) (spatialCube j (spatialCell j x))).toReal ≤ A := by
    intro j hj x
    apply sec3_unit_cell hμ x
    intro y hy
    exact (spatialCube_dist_le hy
      (show x ∈ spatialCube j (spatialCell j x) from rfl)).trans
        (le_of_lt (hn₀ j hj).1)
  have hout : ∀ j ≥ n₀, ∀ᵐ A' ∂ξ, ∀ u : E m,
      pushPAKernel σ A' (outputCube j (outputCell j u)) ≠ ⊤ ∧
      (pushPAKernel σ A' (outputCube j (outputCell j u))).toReal ≤ B := by
    intro j hj
    filter_upwards [hν] with A' hA'
    intro u
    apply sec3_unit_cell hA' u
    intro y hy
    exact (outputCube_dist_le hy
      (show u ∈ outputCube j (outputCell j u) from rfl)).trans
        (le_of_lt (hn₀ j hj).2)
  refine ⟨n * (L * H + 1), n₀, Cs * Co * (A * B), by positivity, ?_⟩
  intro d hd G hG hgood
  obtain ⟨T, hcard, hT, hround⟩ := hmesh d
  have hr : ∀ j ∈ T, 0 < r j ∧ 0 ≤ W j ∧ A * r j ^ n * B ≤ W j := by
    intro j hj
    obtain ⟨hj₀, hj₁⟩ := sec3_scale_bounds j
    refine ⟨Real.rpow_pos_of_pos hj₀ _, by unfold W; positivity, ?_⟩
    have hp : r j ^ n ≤ (sec3Scale j) ^ (D - ε / 2) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj₀.le]
      exact Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ (by linarith)
    calc
      A * r j ^ n * B = A * B * r j ^ n := by ring
      _ ≤ W j := mul_le_mul_of_nonneg_left hp (by positivity)
  have hpt : ∀ j ∈ T, ∀ p ∈ G, q j p ≤ A ∧ v j p ≤ B ∧
      0 ≤ v j p ∧ q j p * v j p ≤ W j * r j := by
    intro j hj p hp
    have hjd := hT j hj
    have hj₀ := (sec3_scale_bounds j).1
    refine ⟨(hsp j (hd.trans hjd) p.2).2, min_le_right _ _,
      le_min ENNReal.toReal_nonneg hB.le, ?_⟩
    calc
      q j p * v j p ≤ q j p *
          ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg
      _ ≤ (sec3Scale j) ^ (D - ε / 4) := hgood p hp j hjd
      _ ≤ A * B * (sec3Scale j) ^ (D - ε / 4) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hj₀.le _) hAB
      _ = W j * r j := by
        unfold W r
        rw [mul_assoc (A * B), ← Real.rpow_add hj₀]
        congr 2
        ring
  obtain ⟨F, hF, hFG, hmass, hbins⟩ :=
    sec3_many_bins (jointSpatialMeasure ξ σ) hfin q v hq A B hA hB.le W r n
      G hG T hr hpt
  refine ⟨F, hF, hFG, ?_, ?_⟩
  · rw [← pow_mul] at hmass
    exact hmass.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.mul_le_mul_left n hcard)) ENNReal.toReal_nonneg)
  · intro F' hF' hsub
    let σ' := restrictSpatialKernel σ F' hF'
    have hpair : ∀ j : ℕ, d ≤ j → j ≤ L * d →
        ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
          (∀ x, (ξ.bind σ') (Metric.closedBall x (sec3Scale j)) ≤ ENNReal.ofReal U) ∧
          (∀ᵐ A' ∂ξ, ∀ u, pushPAKernel σ' A' (Metric.closedBall u (sec3Scale j)) ≤
            ENNReal.ofReal V) ∧
          U * V ≤ Cs * Co * (A * B) * (sec3Scale j) ^ (s + (m : ℝ) - ε) := by
      intro j hj hj'
      obtain ⟨t, ht, htj, hrate⟩ := hround j hj hj'
      obtain ⟨U, V, hU, hV, hUV, hb⟩ := hbins t ht
      have ht₀ := hd.trans (hT t ht)
      have hq' : ∀ p ∈ F', (ξ.bind σ) (spatialCube t (spatialCell t p.2)) ≤
          ENNReal.ofReal U := by
        intro p hp
        exact (ENNReal.ofReal_toReal (hsp t ht₀ p.2).1).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hb p (hsub hp)).1)
      have hv' : ∀ᵐ A' ∂ξ, ∀ x, (A', x) ∈ F' →
          pushPAKernel σ A' (outputCube t (outputCell t (PA A' x))) ≤ ENNReal.ofReal V := by
        filter_upwards [hout t ht₀] with A' hA'
        intro x hx
        obtain ⟨hne, hle⟩ := hA' (PA A' x)
        have hv := (hb (A', x) (hsub hx)).2
        change min ((pushPAKernel σ A') (outputCube t (outputCell t (PA A' x)))).toReal B ≤ V at hv
        rw [min_eq_left hle] at hv
        exact (ENNReal.ofReal_toReal hne).symm.le.trans (ENNReal.ofReal_le_ofReal hv)
      obtain ⟨hs', ho'⟩ := sec3_restricted_cubes ξ σ F' hF' t U V hq' hv'
      have hscale : sec3Scale j ≤ sec3Scale t := by
        rw [sec3_scale_real, sec3_scale_real]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        exact neg_le_neg (by exact_mod_cast htj)
      refine ⟨Cs * U, Co * V, by positivity, by positivity, ?_, ?_, ?_⟩
      · intro x
        exact (measure_mono (Metric.closedBall_subset_closedBall hscale)).trans
          (hsball t (ξ.bind σ') U hU hs' x)
      · filter_upwards [ho'] with A' hA'
        intro u
        exact (measure_mono (Metric.closedBall_subset_closedBall hscale)).trans
          (hoball t (pushPAKernel σ' A') V hV hA' u)
      · calc
          Cs * U * (Co * V) = Cs * Co * (U * V) := by ring
          _ ≤ Cs * Co * W t := mul_le_mul_of_nonneg_left hUV (by positivity)
          _ ≤ Cs * Co * (A * B * (sec3Scale j) ^ (D - ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrate (by positivity)) (by positivity)
          _ = _ := by unfold D; ring
    choose! U V hUV using hpair
    exact ⟨U, V, hUV⟩

private theorem sec3_select_blocks {k m : ℕ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (s ε C : ℝ) (L J n₀ : ℕ)
    (hstep : ∀ d ≥ n₀, ∀ G : Set (Mat k m × Z k m), MeasurableSet G →
      (∀ p ∈ G, ∀ j ≥ d, sec3Unsigned ξ σ s (ε / 4) j p) →
      ∃ F : Set (Mat k m × Z k m), MeasurableSet F ∧ F ⊆ G ∧
        (jointSpatialMeasure ξ σ G).toReal ≤
          (2 : ℝ) ^ J * (jointSpatialMeasure ξ σ F).toReal ∧
        sec3BlockBound ξ σ s ε C L d F)
    (N : ℕ) (hN : n₀ ≤ N) (D : Finset ℕ) (hD : ∀ d ∈ D, N ≤ d)
    (G : Set (Mat k m × Z k m)) (hG : MeasurableSet G)
    (hgood : ∀ p ∈ G, ∀ j ≥ N, sec3Unsigned ξ σ s (ε / 4) j p) :
    ∃ F : Set (Mat k m × Z k m), MeasurableSet F ∧ F ⊆ G ∧
      (jointSpatialMeasure ξ σ G).toReal ≤
        ((2 : ℝ) ^ J) ^ D.card * (jointSpatialMeasure ξ σ F).toReal ∧
      ∀ d ∈ D, sec3BlockBound ξ σ s ε C L d F := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨G, hG, Subset.rfl, by simp, by simp⟩
  | @insert d D hd ih =>
      have hNd := hD d (Finset.mem_insert_self _ _)
      obtain ⟨G', hG', hsub, hmass, hblocks⟩ :=
        ih (fun t ht ↦ hD t (Finset.mem_insert_of_mem ht))
      obtain ⟨F, hF, hFG', hmass', hblock⟩ :=
        hstep d (hN.trans hNd) G' hG'
          (fun p hp j hj ↦ hgood p (hsub hp) j (hNd.trans hj))
      refine ⟨F, hF, hFG'.trans hsub, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hd, pow_succ, mul_assoc]
        exact hmass.trans (mul_le_mul_of_nonneg_left hmass' (by positivity))
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hblock
        · exact sec3_block_mono (hblocks t ht) hFG'

private theorem sec3_mass_after_blocks {N i J : ℕ} {D : Finset ℕ}
    (hcard : (D.card : ℝ) ≤ (N : ℝ) / (i : ℝ))
    {x y : ℝ} (h₁ : (sec3Scale N) ^ (2 / (i : ℝ)) ≤ x)
    (h₂ : x ≤ ((2 : ℝ) ^ J) ^ D.card * y) :
    (sec3Scale N) ^ (((J : ℝ) + 2) / (i : ℝ)) ≤ y := by
  have hcost :
      ((2 : ℝ) ^ J) ^ D.card *
        (sec3Scale N) ^ (((J : ℝ) + 2) / (i : ℝ)) ≤
        (sec3Scale N) ^ (2 / (i : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul,
      sec3_scale_rpow, sec3_scale_rpow,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have h := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  exact le_of_mul_le_mul_left (hcost.trans (h₁.trans h₂)) (by positivity)

private theorem sec3_round_diameter {l : List DepthInterval} {D : Finset ℕ}
    (hD : sec3Depths l D) {r : ℝ}
    (hr : ∃ iv ∈ l, sec3Scale iv.b ≤ r ∧ r ≤ sec3Scale iv.a)
    (hvalid : ∀ iv ∈ l, iv.a ≤ iv.b) :
    ∃ j : ℕ, (∃ d ∈ D, d ≤ j ∧ j ≤ 2 * d) ∧
      r ≤ sec3Scale j ∧ sec3Scale j ≤ 2 * r := by
  classical
  obtain ⟨iv, hiv, hb, ha⟩ := hr
  let S := (Finset.Icc iv.a iv.b).filter (fun j ↦ r ≤ sec3Scale j)
  have hS : S.Nonempty :=
    ⟨iv.a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hvalid iv hiv⟩, ha⟩⟩
  let j := S.max' hS
  obtain ⟨hmem, hjr⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  obtain ⟨haj, hjb⟩ := Finset.mem_Icc.mp hmem
  refine ⟨j, hD iv hiv j haj hjb, hjr, ?_⟩
  by_cases he : j = iv.b
  · rw [he]
    linarith [(sec3_scale_bounds iv.b).1]
  · have hlt : sec3Scale (j + 1) < r := by
      by_contra! h
      have hmem' : j + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, by omega⟩, h⟩
      have : j + 1 ≤ j := S.le_max' _ hmem'
      omega
    have heq : sec3Scale j = 2 * sec3Scale (j + 1) := by
      simp only [sec3Scale, zpow_neg, zpow_natCast, pow_succ]
      field_simp
    linarith

private theorem sec3_mass_cap {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {K : Set X} (hK : IsCompact K) (D C : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ρ : Measure X, ρ Kᶜ = 0 →
      AllScaleBallBound ρ D C → ρ univ ≤ ENNReal.ofReal M := by
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : X ↦ Metric.ball x 1) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨1 + (S.card : ℝ) * (1 + |C|), by positivity, ?_⟩
  intro ρ hs hb
  calc
    ρ univ = ρ (K ∪ Kᶜ) := by rw [union_compl_self]
    _ ≤ ρ K + ρ Kᶜ := measure_union_le _ _
    _ = ρ K := by rw [hs, add_zero]
    _ ≤ ρ (⋃ x ∈ S, Metric.ball x 1) := measure_mono hS
    _ ≤ ENNReal.ofReal ((S.card : ℝ) * (1 + |C|)) := by
      apply sec3_finite_union_bound
      intro x hx
      have h := hb 1 zero_lt_one le_rfl x
      rw [Real.one_rpow, mul_one] at h
      exact (measure_mono Metric.ball_subset_closedBall).trans
        (h.trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self C])))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

private theorem sec3_integrate_cubes {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (g : ℕ → I → X → ℝ) (hg : ∀ j i, Measurable (g j i))
    (N : ℕ) (a δ C B M : ℝ) (hδ : 0 < δ)
    (hC : 0 < C) (hB : 0 < B) (hM : 0 < M)
    (hm : μ univ ≤ ENNReal.ofReal M)
    (hsq : ∀ j, ∫⁻ x, (∑' i, ENNReal.ofReal ((g j i x) ^ 2)) ∂μ ≤
      ENNReal.ofReal ((sec3Scale j) ^ (a + δ) *
        (C * (sec3Scale N) ^ δ * (sec3Scale j) ^ δ)))
    (hcov : ∀ᵐ x ∂μ, ∃ S : Finset (ℕ × I),
      (∀ c ∈ S, N ≤ c.1) ∧
      (∑ c ∈ S, (sec3Scale c.1) ^ a) ≤ B ∧
      f x ≤ ∑ c ∈ S, g c.1 c.2 x) :
    ∫ x, f x ∂μ ≤
      (B * M + C * (∑' j : ℕ, (sec3Scale j) ^ δ)) * (sec3Scale N) ^ δ := by
  classical
  let W := fun j ↦ (sec3Scale j) ^ (a + δ)
  let Z := fun j x ↦ ENNReal.ofReal (W j)⁻¹ *
    (∑' i, ENNReal.ofReal ((g j i x) ^ 2))
  have hW : ∀ j, 0 < W j := fun j ↦
    Real.rpow_pos_of_pos (sec3_scale_bounds j).1 _
  have hZ' : ∀ j, Measurable (fun x ↦ ∑' i, ENNReal.ofReal ((g j i x) ^ 2)) := by
    intro j
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    refine Measurable.iSup fun s : Finset I ↦ ?_
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hg j i).pow_const 2).ennreal_ofReal.add ih
  have hZ : ∀ j, Measurable (Z j) :=
    fun j ↦ measurable_const.mul (hZ' j)
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (B * (sec3Scale N) ^ δ) + ∑' j, Z j x := by
    filter_upwards [hcov] with x hx
    obtain ⟨S, hS, hcost, htrace⟩ := hx
    have hwcost : (∑ c ∈ S, W c.1) ≤ B * (sec3Scale N) ^ δ := by
      calc
        _ ≤ ∑ c ∈ S, (sec3Scale c.1) ^ a * (sec3Scale N) ^ δ := by
          apply Finset.sum_le_sum
          intro c hc
          unfold W
          rw [Real.rpow_add (sec3_scale_bounds c.1).1]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sec3_scale_bounds c.1).1.le _)
          apply Real.rpow_le_rpow (sec3_scale_bounds c.1).1.le _ hδ.le
          rw [sec3_scale_real, sec3_scale_real]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          exact neg_le_neg (by exact_mod_cast hS c hc)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hcost
            (Real.rpow_nonneg (sec3_scale_bounds N).1.le _)
    let R := fun c : ℕ × I ↦ (W c.1)⁻¹ * (g c.1 c.2 x) ^ 2
    have hR : ∀ c, 0 ≤ R c := fun c ↦
      mul_nonneg (inv_nonneg.mpr (hW c.1).le) (sq_nonneg _)
    have hsum : f x ≤ B * (sec3Scale N) ^ δ + ∑ c ∈ S, R c := by
      calc
        _ ≤ ∑ c ∈ S, g c.1 c.2 x := htrace
        _ ≤ ∑ c ∈ S, (W c.1 + R c) := by
          apply Finset.sum_le_sum
          intro c hc
          have hw := hW c.1
          unfold R
          rw [inv_mul_eq_div]
          field_simp
          nlinarith [sq_nonneg (W c.1 - g c.1 c.2 x), sq_nonneg (W c.1),
            sq_nonneg (g c.1 c.2 x)]
        _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add_left hwcost _
    refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
    rw [ENNReal.ofReal_add
      (mul_nonneg hB.le (Real.rpow_nonneg (sec3_scale_bounds N).1.le _))
      (Finset.sum_nonneg fun c _ ↦ hR c),
      ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hR c)]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑' c : ℕ × I, ENNReal.ofReal (R c) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        exact le_iSup (fun s : Finset (ℕ × I) ↦ ∑ c ∈ s, ENNReal.ofReal (R c)) S
      _ = ∑' j, Z j x := by
        refine (ENNReal.tsum_prod
          (f := fun (j : ℕ) (i : I) ↦ ENNReal.ofReal (R (j, i)))).trans ?_
        apply tsum_congr
        intro j
        unfold Z
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        change ENNReal.ofReal ((W j)⁻¹ * (g j i x) ^ 2) = _
        exact ENNReal.ofReal_mul (inv_nonneg.mpr (hW j).le)
  have hgeo : Summable (fun j ↦ (sec3Scale j) ^ δ) := by
    simp_rw [sec3_scale_geometric]
    apply summable_geometric_of_lt_one (by positivity)
    calc
      (2 : ℝ) ^ (-δ) < 2 ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hiZ : ∀ j, ∫⁻ x, Z j x ∂μ ≤
      ENNReal.ofReal (C * (sec3Scale N) ^ δ * (sec3Scale j) ^ δ) := by
    intro j
    unfold Z
    rw [lintegral_const_mul _ (hZ' j)]
    refine (mul_le_mul_right (hsq j) _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hW j).le)]
    change ENNReal.ofReal ((W j)⁻¹ * (W j * _)) ≤ _
    rw [inv_mul_cancel_left₀ (hW j).ne']
  have hn := (sec3_scale_bounds N).1
  have hser : 0 ≤ ∑' j : ℕ, (sec3Scale j) ^ δ :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (sec3_scale_bounds j).1.le _
  have hi : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal ((B * M + C * (∑' j : ℕ, (sec3Scale j) ^ δ)) *
        (sec3Scale N) ^ δ) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_tsum (fun j ↦ (hZ j).aemeasurable)]
    refine (add_le_add (mul_le_mul_right hm _) (ENNReal.tsum_le_tsum hiZ)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * (sec3Scale N) ^ δ),
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (by positivity : 0 ≤ C * (sec3Scale N) ^ δ)
          (Real.rpow_nonneg (sec3_scale_bounds j).1.le _))
        (hgeo.mul_left _), tsum_mul_left,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₀) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans
    (ENNReal.toReal_ofReal (by positivity)).le

private theorem sec3_floor_offset (j : ℕ) {R : ℝ} {M : ℤ}
    (hM : R + 1 ≤ (M : ℝ)) {x z : ℝ}
    (hx : |x - z| ≤ R * sec3Scale j) :
    ⌊(2 : ℝ) ^ j * x⌋ - ⌊(2 : ℝ) ^ j * z⌋ ∈ Finset.Icc (-M) M := by
  have hdiff : |(2 : ℝ) ^ j * x - (2 : ℝ) ^ j * z| ≤ R := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j)]
    calc
      _ ≤ (2 : ℝ) ^ j * (R * sec3Scale j) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = R := by
        rw [sec3Scale, zpow_neg, zpow_natCast]
        field_simp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
  have hx₁ := Int.floor_le ((2 : ℝ) ^ j * x)
  have hx₂ := Int.lt_floor_add_one ((2 : ℝ) ^ j * x)
  have hz₁ := Int.floor_le ((2 : ℝ) ^ j * z)
  have hz₂ := Int.lt_floor_add_one ((2 : ℝ) ^ j * z)
  rw [Finset.mem_Icc]
  constructor
  · have h : (-(M : ℝ)) ≤
        (⌊(2 : ℝ) ^ j * x⌋ : ℝ) - (⌊(2 : ℝ) ^ j * z⌋ : ℝ) := by
      linarith
    exact_mod_cast h
  · have h : (⌊(2 : ℝ) ^ j * x⌋ : ℝ) - (⌊(2 : ℝ) ^ j * z⌋ : ℝ) ≤
        (M : ℝ) := by
      linarith
    exact_mod_cast h

private abbrev Sec3Index (k m : ℕ) := (Fin k → ℤ) × (Fin m → ℤ)

set_option maxHeartbeats 800000 in
private theorem sec3_ball_indices {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) :
    ∃ b : ℕ, ∀ (j : ℕ) (c : E (m + k)) (r : ℝ), r ≤ sec3Scale j →
      ∃ f : Fin b → Sec3Index k m, ∀ (x : Z k m) (q : Sec3Index k m),
        sec3Chart Q x ∈ Metric.ball c (r / 2) →
        x ∈ closure (spatialCube j q) → ∃ t, f t = q := by
  classical
  let P := (sec3Chart Q).symm.toContinuousLinearMap
  let M : ℤ := ⌈‖P‖ + 1⌉
  have hM : ‖P‖ + 1 ≤ (M : ℝ) := Int.le_ceil _
  let S := Finset.Icc (-M) M
  let I := (Fin k → ↥S) × (Fin m → ↥S)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, ?_⟩
  intro j c r hr
  let z := (sec3Chart Q).symm c
  let w := spatialCell j z
  let shift : I → Sec3Index k m := fun t ↦
    (fun i ↦ (t.1 i).val + w.1 i, fun i ↦ (t.2 i).val + w.2 i)
  refine ⟨fun t ↦ shift (e.symm t), ?_⟩
  intro x q hx hq
  have ho : IsOpen ((sec3Chart Q) ⁻¹' Metric.ball c (r / 2)) :=
    Metric.isOpen_ball.preimage (sec3Chart Q).continuous
  obtain ⟨y, hy, hyq⟩ :=
    (mem_closure_iff.mp hq) _ ho hx
  change spatialCell j y = q at hyq
  subst q
  have hyd : dist (sec3Chart Q y) c < r / 2 := Metric.mem_ball.mp hy
  have hyz : ‖y - z‖ ≤ ‖P‖ * sec3Scale j := by
    have he : P (sec3Chart Q y - c) = y - z := by
      rw [map_sub]
      change (sec3Chart Q).symm (sec3Chart Q y) - z = y - z
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [← he]
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    linarith [dist_nonneg (x := sec3Chart Q y) (y := c)]
  have h₁ : ∀ i : Fin k, (spatialCell j y).1 i - w.1 i ∈ S := by
    intro i
    apply sec3_floor_offset j hM
    rw [← Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (y.1 - z.1) i
    exact h.trans ((show ‖y.1 - z.1‖ ≤ ‖y - z‖ from
      le_max_left ‖y.1 - z.1‖ ‖y.2 - z.2‖).trans hyz)
  have h₂ : ∀ i : Fin m, (spatialCell j y).2 i - w.2 i ∈ S := by
    intro i
    apply sec3_floor_offset j hM
    rw [← Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (y.2 - z.2) i
    exact h.trans ((show ‖y.2 - z.2‖ ≤ ‖y - z‖ from
      le_max_right ‖y.1 - z.1‖ ‖y.2 - z.2‖).trans hyz)
  let t : I :=
    (fun i ↦ ⟨(spatialCell j y).1 i - w.1 i, h₁ i⟩,
      fun i ↦ ⟨(spatialCell j y).2 i - w.2 i, h₂ i⟩)
  refine ⟨e t, ?_⟩
  change shift (e.symm (e t)) = spatialCell j y
  rw [e.symm_apply_apply]
  apply Prod.ext
  · funext i
    exact sub_add_cancel _ _
  · funext i
    exact sub_add_cancel _ _

private theorem sec3_sum_image {I J : Type*} [DecidableEq J]
    (S : Finset I) (f : I → J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ j ∈ S.image f, w j ≤ ∑ i ∈ S, w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.image_insert, Finset.sum_insert hi]
      by_cases h : f i ∈ S.image f
      · rw [Finset.insert_eq_of_mem h]
        exact ih.trans (le_add_of_nonneg_left (hw _))
      · rw [Finset.sum_insert h]
        exact add_le_add le_rfl ih

set_option maxHeartbeats 800000 in
private theorem sec3_cube_cover {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    {b : ℕ}
    (hb : ∀ (j : ℕ) (c : E (m + k)) (r : ℝ), r ≤ sec3Scale j →
      ∃ f : Fin b → Sec3Index k m, ∀ (x : Z k m) (q : Sec3Index k m),
        sec3Chart Q x ∈ Metric.ball c (r / 2) →
        x ∈ closure (spatialCube j q) → ∃ t, f t = q)
    {a : ℝ} (ha : 0 < a)
    {l : List DepthInterval} {D : Finset ℕ}
    (hvalid : ∀ iv ∈ l, iv.a ≤ iv.b) (hD : sec3Depths l D)
    {U : Set (Z k m)} {V : Set (E (m + k))}
    (hsub : sec3Chart Q '' U ⊆ V) (hcov : HasOpenBallCover V a l) :
    ∃ S : Finset (ℕ × Sec3Index k m),
      (∀ c ∈ S, ∃ d ∈ D, d ≤ c.1 ∧ c.1 ≤ 2 * d) ∧
      (∑ c ∈ S, (sec3Scale c.1) ^ a) ≤ 1 + (b : ℝ) * (2 : ℝ) ^ a ∧
      ∀ x ∈ U, ∃ j : ℕ, ∀ q, x ∈ closure (spatialCube j q) → (j, q) ∈ S := by
  classical
  obtain ⟨n, c, r, hr, hcover, hcost⟩ := hcov
  have hround : ∀ i : Fin n, ∃ j : ℕ,
      (∃ d ∈ D, d ≤ j ∧ j ≤ 2 * d) ∧ r i ≤ sec3Scale j ∧ sec3Scale j ≤ 2 * r i :=
    fun i ↦ sec3_round_diameter hD (hr i).2 hvalid
  choose j hj using hround
  choose f hf using fun i ↦ hb (j i) (c i) (r i) (hj i).2.1
  let T : Finset (Fin n × Fin b) := Finset.univ ×ˢ Finset.univ
  let F : Fin n × Fin b → ℕ × Sec3Index k m :=
    fun p ↦ (j p.1, f p.1 p.2)
  refine ⟨T.image F, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hj p.1).1
  · have hsum : (∑ i, (sec3Scale (j i)) ^ a) ≤ (2 : ℝ) ^ a := by
      calc
        _ ≤ ∑ i, (2 : ℝ) ^ a * (r i) ^ a := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hr i).1.le]
          exact Real.rpow_le_rpow (sec3_scale_bounds _).1.le (hj i).2.2 ha.le
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
            (by rw [mul_one])
    calc
      _ ≤ ∑ p ∈ T, (sec3Scale (F p).1) ^ a :=
        sec3_sum_image T F (fun v ↦ (sec3Scale v.1) ^ a)
          (fun v ↦ Real.rpow_nonneg (sec3_scale_bounds _).1.le _)
      _ = (b : ℝ) * ∑ i, (sec3Scale (j i)) ^ a := by
        unfold T F
        rw [Finset.sum_product]
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ (b : ℝ) * (2 : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hsub ⟨x, hx, rfl⟩))
    refine ⟨j i, fun q hq ↦ ?_⟩
    obtain ⟨t, ht⟩ := hf i x q hi hq
    exact Finset.mem_image.mpr ⟨(i, t), by simp [T], Prod.ext rfl ht⟩

private theorem sec3_ae_output_cover {m k : ℕ}
    {K : Set (E (m + k))} (hK : IsCompact K)
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (a : ℝ) (l : List DepthInterval)
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F)
    (hcov : F ⊆ sec3CoverEvent K Q a l) :
    let σ' := restrictSpatialKernel σ F hF
    ∀ᵐ p ∂(jointOutputMeasure ξ (pushPAKernel σ')),
      HasOpenBallCover
        (sectionAt K (rotate Q (graphSubspace p.1)).1
          (sec3Chart Q (0, p.2))) a l := by
  let e : Mat k m × E m → Mat k m × Z k m :=
    fun p ↦ (p.1, (0, p.2))
  have he : Measurable e :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let φ : Mat k m × Z k m → Mat k m × E m :=
    fun p ↦ (p.1, PA p.1 p.2)
  have hφ : Measurable φ := measurable_fst.prodMk continuous_PA.measurable
  dsimp only
  rw [jointOutputMeasure_eq_map_jointSpatialMeasure,
    jointSpatialMeasure_restrictSpatialKernel]
  change ∀ᵐ p ∂((jointSpatialMeasure ξ σ).restrict F).map φ,
    e p ∈ sec3CoverEvent K Q a l
  apply (ae_map_iff hφ.aemeasurable
    ((sec3_open_cover_event K hK Q a l).measurableSet.preimage he)).mpr
  filter_upwards [ae_restrict_mem hF] with p hp
  have hsec :
      sectionAt K (rotate Q (graphSubspace p.1)).1
        (sec3Chart Q (0, PA p.1 p.2)) =
      sectionAt K (rotate Q (graphSubspace p.1)).1
        (sec3Chart Q p.2) := by
    ext y
    rw [sec3_mem_section_iff, sec3_mem_section_iff]
    simp [PA]
  change HasOpenBallCover (sectionAt K (rotate Q (graphSubspace p.1)).1
    (sec3Chart Q (0, PA p.1 p.2))) a l
  rw [hsec]
  exact hcov hp

private theorem sec3_abs_ball_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {ρ : Measure X} {D C : ℝ} (h : AllScaleBallBound ρ D C) :
    AllScaleBallBound ρ D |C| := by
  intro t ht ht' x
  exact (h t ht ht' x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.le _)))

private theorem sec3_compact_radius {X : Type*} [PseudoMetricSpace X] [Zero X]
    {K : Set X} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  exact ⟨1 + |r|, by positivity,
    hr.trans (Metric.closedBall_subset_closedBall (by linarith [le_abs_self r]))⟩

private theorem sec3_matBox_ball {m k : ℕ} {B : ℝ} (hB : 0 < B) :
    matBox k m B ⊆ Metric.closedBall 0 B := by
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Matrix.norm_le_iff hB.le).mpr
  intro i j
  rw [Real.norm_eq_abs]
  exact hA i j

private theorem sec3_restricted_support {m k : ℕ}
    {K : Set (Z k m)} (hK : IsCompact K)
    {R : ℝ}
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F)
    (hpt : ∀ p ∈ F, p.2 ∈ K ∧ PA p.1 p.2 ∈ Metric.closedBall 0 R) :
    let σ' := restrictSpatialKernel σ F hF
    (ξ.bind σ') Kᶜ = 0 ∧
      ∀ A, pushPAKernel σ' A (Metric.closedBall 0 R)ᶜ = 0 := by
  let σ' := restrictSpatialKernel σ F hF
  have hm := hK.isClosed.measurableSet.compl
  constructor
  · change (ξ.bind σ') Kᶜ = 0
    rw [Measure.bind_apply hm σ'.measurable.aemeasurable]
    have hz : ∀ A, σ' A Kᶜ = 0 := by
      intro A
      change (σ A).restrict (Prod.mk A ⁻¹' F) Kᶜ = 0
      rw [Measure.restrict_apply hm]
      have he : Kᶜ ∩ Prod.mk A ⁻¹' F = ∅ := by
        ext x
        exact iff_false_intro fun hx ↦ hx.1 (hpt (A, x) hx.2).1
      rw [he, measure_empty]
    simp_rw [hz]
    simp
  · intro A
    have hPA : Measurable (PA A) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    have hclosed : MeasurableSet (Metric.closedBall (0 : E m) R)ᶜ :=
      Metric.isClosed_closedBall.measurableSet.compl
    change ((σ A).restrict (Prod.mk A ⁻¹' F)).map (PA A)
      (Metric.closedBall 0 R)ᶜ = 0
    rw [Measure.map_apply hPA hclosed, Measure.restrict_apply (hPA hclosed)]
    have he : PA A ⁻¹' (Metric.closedBall 0 R)ᶜ ∩ Prod.mk A ⁻¹' F = ∅ := by
      ext x
      exact iff_false_intro fun hx ↦ hx.1 (hpt (A, x) hx.2).2
    rw [he, measure_empty]

private theorem sec3_square_rate {N d j : ℕ}
    (hNd : N ≤ d) (hdj : d ≤ j) (hjd : j ≤ 2 * d)
    {a δ u v : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hu : a + 3 * δ ≤ u) (hv : 2 * (a + 3 * δ) ≤ v)
    {C P R : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hR : 0 ≤ R) :
    C * (P * (sec3Scale j) ^ u + R * (sec3Scale d) ^ v) ≤
      (sec3Scale j) ^ (a + δ) *
        (C * (P + R) * (sec3Scale N) ^ δ * (sec3Scale j) ^ δ) := by
  obtain ⟨hj₀, hj₁⟩ := sec3_scale_bounds j
  have h₁ : (sec3Scale j) ^ u ≤ (sec3Scale j) ^ (a + 3 * δ) :=
    Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ hu
  have h₂ : (sec3Scale d) ^ v ≤ (sec3Scale j) ^ (a + 3 * δ) := by
    rw [sec3_scale_rpow, sec3_scale_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hjd' : (j : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hjd
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right hjd' (by positivity : 0 ≤ a + 3 * δ)]
  have h₃ : (sec3Scale j) ^ δ ≤ (sec3Scale N) ^ δ := by
    apply Real.rpow_le_rpow hj₀.le _ hδ.le
    rw [sec3_scale_real, sec3_scale_real]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact neg_le_neg (by exact_mod_cast hNd.trans hdj)
  have he : (sec3Scale j) ^ (a + 3 * δ) =
      (sec3Scale j) ^ (a + δ) * (sec3Scale j) ^ δ * (sec3Scale j) ^ δ := by
    rw [← Real.rpow_add hj₀, ← Real.rpow_add hj₀]
    congr 1
    ring
  calc
    _ ≤ C * (P * (sec3Scale j) ^ (a + 3 * δ) +
        R * (sec3Scale j) ^ (a + 3 * δ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₁ hP)
          (mul_le_mul_of_nonneg_left h₂ hR)) hC
    _ = (sec3Scale j) ^ (a + δ) *
        (C * (P + R) * (sec3Scale j) ^ δ * (sec3Scale j) ^ δ) := by
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)

set_option maxHeartbeats 3200000 in
private theorem sec3_trace_decay {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m) (hTr : FractionalTraceInputs k m part)
    {K : Set (E (m + k))} (hK : IsCompact K)
    {K' : Set (Z k m)} (hK' : IsCompact K')
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    {θ s d_plus a ε B_chart : ℝ}
    (hθ0 : 0 ≤ θ) (hθk : θ < k) (hB : 0 < B_chart)
    (hdplus : d_plus < 2 * s - (m : ℝ) - θ)
    (ha : 0 < a) (hε : 0 < ε)
    (hgap : 0 < s - (m : ℝ) - a - ε)
    (hgapθ : 0 < s - (m : ℝ) - θ - ε)
    (L : ℕ) (hL : 2 ≤ L)
    (hLgap : 2 * a + 1 <
      2 * (L : ℝ) * ((s + (s + (m : ℝ) - d_plus) - θ) / 2 - (m : ℝ)))
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {C_ξ C_σ C_μ C_ν C : ℝ} (hC : 0 < C)
    (hfin : jointSpatialMeasure ξ σ univ < ⊤)
    (hξ_supp : ξ (matBox k m B_chart)ᶜ = 0)
    (hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ)
    (hσ_supp : ∀ᵐ A ∂ξ, σ A K'ᶜ = 0 ∧ AllScaleBallBound (σ A) s C_σ)
    (hμ_ball : AllScaleBallBound (ξ.bind σ) s C_μ)
    (hν_ball : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus) C_ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ (D : Finset ℕ) (l : List DepthInterval),
      (∀ d ∈ D, N ≤ d) → (D.card : ℝ) ≤ (N : ℝ) →
      (∀ iv ∈ l, iv.a ≤ iv.b) → sec3Depths l D →
      ∀ (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F),
      (∀ p ∈ F, p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧ sec3Chart Q p.2 ∈ K) →
      F ⊆ sec3CoverEvent K Q a l →
      (∀ d ∈ D, sec3BlockBound ξ σ s ε C L d F) →
      let σ' := restrictSpatialKernel σ F hF
      ∫ p, hTr.trace (ξ.bind σ') ξ (pushPAKernel σ') p
        ∂(jointOutputMeasure ξ (pushPAKernel σ')) ≤ C_tr * (sec3Scale N) ^ δ := by
  classical
  let K₀ := K' ∩ (sec3Chart Q) ⁻¹' K
  have hK₀ : IsCompact K₀ :=
    hK'.inter_right (hK.isClosed.preimage (sec3Chart Q).continuous)
  obtain ⟨Rs, hRs, hKs⟩ := sec3_compact_radius hK₀
  let X := Metric.closedBall (0 : Mat k m) B_chart
  have hX : IsCompact X := isCompact_closedBall _ _
  have hbox : matBox k m B_chart ⊆ X := sec3_matBox_ball hB
  have hξX : ξ Xᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    exact (measure_mono (show Xᶜ ⊆ (matBox k m B_chart)ᶜ from
      fun _ h h' ↦ h (hbox h'))).trans hξ_supp.le
  let Y := (fun p : Mat k m × Z k m ↦ PA p.1 p.2) '' (X ×ˢ K₀)
  have hY : IsCompact Y := (hX.prod hK₀).image continuous_PA
  obtain ⟨Ro, hRo, hYo⟩ := sec3_compact_radius hY
  let β := s + (m : ℝ) - d_plus
  let γ := (s + β - θ) / 2 - (m : ℝ)
  have hγ : 0 < γ := by unfold γ β; linarith
  let δ := min (s - (m : ℝ) - a - ε) (1 / 2 : ℝ) / 3
  have hδ : 0 < δ := by
    unfold δ
    exact div_pos (lt_min hgap (by norm_num)) (by norm_num)
  have hu : a + 3 * δ ≤ s - (m : ℝ) - ε := by
    unfold δ
    linarith [min_le_left (s - (m : ℝ) - a - ε) (1 / 2 : ℝ)]
  have hv : 2 * (a + 3 * δ) ≤ 2 * (L : ℝ) * γ := by
    change 2 * a + 1 < 2 * (L : ℝ) * γ at hLgap
    unfold δ
    linarith [min_le_right (s - (m : ℝ) - a - ε) (1 / 2 : ℝ)]
  obtain ⟨Mμ, hMμ, hcapμ⟩ := sec3_mass_cap hK₀ s |C_μ|
  obtain ⟨Mξ, hMξ, hcapξ⟩ :=
    sec3_mass_cap hX ((m * k : ℝ) - θ) |C_ξ|
  obtain ⟨Mν, hMν, hcapν⟩ :=
    sec3_mass_cap (isCompact_closedBall (0 : E m) Ro) β |C_ν|
  have hξb := sec3_abs_ball_bound hξ_ball
  have hξM := hcapξ ξ hξX hξb
  obtain ⟨Csq, hCsq, hsquare⟩ :=
    hTr.cube_square_bound B_chart Rs Ro hB hRs hRo θ s β s ε L
      hθ0 hθk hγ hε hgapθ (by omega)
  obtain ⟨b, hb⟩ := sec3_ball_indices Q
  let B := 1 + (b : ℝ) * (2 : ℝ) ^ a
  let P := Mμ * (|C_ξ| + Mξ) * C
  let R := (|C_μ| + Mμ) ^ 2 * (|C_ν| + Mν) * (|C_ξ| + Mξ)
  let C₁ := Csq * (P + R)
  let M := Mν * Mξ
  have hB₁ : 0 < B := by unfold B; positivity
  have hP : 0 < P := by unfold P; positivity
  have hR : 0 < R := by unfold R; positivity
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hM : 0 < M := mul_pos hMν hMξ
  have hser : 0 ≤ ∑' j : ℕ, (sec3Scale j) ^ δ :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (sec3_scale_bounds j).1.le _
  refine ⟨δ, hδ, B * M + C₁ * (∑' j : ℕ, (sec3Scale j) ^ δ),
    by positivity, ?_⟩
  intro N hN D l hND hcard hvalid hdepth F hF hpt hcov hblocks
  let σ' := restrictSpatialKernel σ F hF
  let μ := ξ.bind σ'
  let ν := pushPAKernel σ'
  let Λ := jointOutputMeasure ξ ν
  have hpt' : ∀ p ∈ F, p.2 ∈ K₀ ∧ PA p.1 p.2 ∈ Metric.closedBall 0 Ro := by
    intro p hp
    obtain ⟨hA, hx, hy⟩ := hpt p hp
    have hx₀ : p.2 ∈ K₀ := ⟨hx, hy⟩
    exact ⟨hx₀, hYo ⟨p, ⟨hbox hA, hx₀⟩, rfl⟩⟩
  obtain ⟨hμK, hνR⟩ := sec3_restricted_support hK₀ ξ σ F hF hpt'
  have hμK' : μ K₀ᶜ = 0 := hμK
  have hμR : μ (Metric.closedBall 0 Rs)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    exact (measure_mono (show (Metric.closedBall 0 Rs)ᶜ ⊆ K₀ᶜ from
      fun _ hx hx' ↦ hx (hKs hx'))).trans hμK'.le
  have hμb : AllScaleBallBound μ s |C_μ| :=
    sec3_abs_ball_bound (AllScaleBallBound.of_le
      (bind_restrictSpatialKernel_le ξ σ F hF) hμ_ball)
  have hμM := hcapμ μ hμK' hμb
  have hνall : ∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 Ro)ᶜ = 0 ∧
      ν A univ ≤ ENNReal.ofReal Mν ∧ AllScaleBallBound (ν A) β |C_ν| := by
    filter_upwards [hν_ball] with A hA
    have hb' : AllScaleBallBound (ν A) β |C_ν| :=
      sec3_abs_ball_bound (AllScaleBallBound.of_le
        (pushPAKernel_restrictSpatialKernel_le σ F hF A) hA)
    exact ⟨hνR A, hcapν (ν A) (hνR A) hb', hb'⟩
  have hΛM : Λ univ ≤ ENNReal.ofReal M := by
    unfold Λ
    rw [jointOutputMeasure_apply ξ ν MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _A : Mat k m, ENNReal.ofReal Mν ∂ξ := by
        apply lintegral_mono_ae
        filter_upwards [hνall] with A hA
        rw [preimage_univ]
        exact hA.2.1
      _ = ENNReal.ofReal Mν * ξ univ := lintegral_const _
      _ ≤ ENNReal.ofReal Mν * ENNReal.ofReal Mξ := mul_le_mul_right hξM _
      _ = ENNReal.ofReal M := (ENNReal.ofReal_mul hMν.le).symm
  have hpath := hTr.path_measure_on_fiber B_chart Rs Ro hB hRs hRo
    θ s β hθ0 hθk hγ K₀ hK₀ hKs μ ξ ν |C_μ| |C_ξ| |C_ν|
    hμK' hμb hξ_supp hξb
    (by
      filter_upwards [hνall] with A hA
      exact ⟨hA.1, hA.2.2⟩)
  have hcoverAE := sec3_ae_output_cover hK Q a l ξ σ F hF hcov
  let ok : ℕ → Prop := fun j ↦ ∃ d ∈ D, d ≤ j ∧ j ≤ 2 * d
  let g : ℕ → Sec3Index k m → Mat k m × E m → ℝ :=
    fun j q p ↦ if ok j then hTr.cubeTrace μ ξ ν j q p else 0
  have hg : ∀ j q, Measurable (g j q) := by
    intro j q
    by_cases hj : ok j
    · simpa only [g, if_pos hj] using hTr.cubeTrace_measurable μ ξ ν j q
    · simp only [g, if_neg hj]
      exact measurable_const
  have hsq : ∀ j, ∫⁻ p, (∑' q, ENNReal.ofReal ((g j q p) ^ 2)) ∂Λ ≤
      ENNReal.ofReal ((sec3Scale j) ^ (a + δ) *
        (C₁ * (sec3Scale N) ^ δ * (sec3Scale j) ^ δ)) := by
    intro j
    by_cases hj : ok j
    · obtain ⟨d, hd, hdj, hjd⟩ := hj
      have hjL : j ≤ L * d := hjd.trans (Nat.mul_le_mul_right _ hL)
      obtain ⟨U, V, hUV⟩ := hblocks d hd F hF Subset.rfl
      have hsq' := hsquare d j hdj hjL μ ξ ν Mμ |C_μ| Mξ |C_ξ| Mν |C_ν| C U V
        hMμ.le (abs_nonneg _) hMξ.le (abs_nonneg _) hMν.le (abs_nonneg _) hC.le
        hμR hμM hμb hξ_supp hξM hξb hνall hUV
      have hj' : ok j := ⟨d, hd, hdj, hjd⟩
      simp only [g, if_pos hj']
      refine hsq'.trans (ENNReal.ofReal_le_ofReal ?_)
      exact sec3_square_rate (hND d hd) hdj hjd ha hδ hu hv hCsq.le hP.le hR.le
    · simp [g, hj]
  have hcover : ∀ᵐ p ∂Λ, ∃ S : Finset (ℕ × Sec3Index k m),
      (∀ c ∈ S, N ≤ c.1) ∧
      (∑ c ∈ S, (sec3Scale c.1) ^ a) ≤ B ∧
      hTr.trace μ ξ ν p ≤ ∑ c ∈ S, g c.1 c.2 p := by
    filter_upwards [hpath, hcoverAE] with p hp hc
    obtain ⟨π, hπsupp, hπmass, hπ⟩ := hp.2.2
    let U := {x ∈ K₀ | PA p.1 x = p.2}
    have hsub : sec3Chart Q '' U ⊆
        sectionAt K (rotate Q (graphSubspace p.1)).1
          (sec3Chart Q (0, p.2)) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [sec3_mem_section_iff, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨hx.1.2, ?_⟩
      rw [hx.2]
      simp [PA]
    obtain ⟨S, hS, hcost, hmeet⟩ :=
      sec3_cube_cover Q hb ha hvalid hdepth hsub hc
    refine ⟨S, ?_, hcost, ?_⟩
    · intro c hc'
      obtain ⟨d, hd, hdj, _⟩ := hS c hc'
      exact (hND d hd).trans hdj
    · have hπU : π univ ≤ π U := by
        calc
          π univ = π (U ∪ Uᶜ) := by rw [union_compl_self]
          _ ≤ π U + π Uᶜ := measure_union_le _ _
          _ = π U := by
            have hz : π Uᶜ = 0 := hπsupp
            rw [hz, add_zero]
      have hbound : π U ≤ ENNReal.ofReal
          (∑ c ∈ S, hTr.cubeTrace μ ξ ν c.1 c.2 p) := by
        refine (hπ S U Subset.rfl ?_).1
        intro x hx
        obtain ⟨j, hj⟩ := hmeet x hx
        exact ⟨j, fun q hq ↦ ⟨(j, q), hj q hq, Subset.rfl⟩⟩
      have ht : ENNReal.ofReal (hTr.trace μ ξ ν p) ≤ ENNReal.ofReal
          (∑ c ∈ S, hTr.cubeTrace μ ξ ν c.1 c.2 p) :=
        hπmass.symm.le.trans (hπU.trans hbound)
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rw [ENNReal.toReal_ofReal (hTr.trace_nonneg μ ξ ν p),
        ENNReal.toReal_ofReal (Finset.sum_nonneg
          fun c _ ↦ hTr.cubeTrace_nonneg μ ξ ν c.1 c.2 p)] at hreal
      refine hreal.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro c hc'
      have hok : ok c.1 := hS c hc'
      simp only [g, if_pos hok]
  exact sec3_integrate_cubes Λ (hTr.trace μ ξ ν) (hTr.trace_measurable μ ξ ν)
    (hTr.trace_nonneg μ ξ ν) g hg N a δ C₁ B M hδ hC₁ hB₁ hM hΛM hsq hcover

private theorem sec3_inverse_power_sequence {N : ℕ → ℕ}
    {J : ℕ} {f : ℕ → ℝ}
    (h : ∀ q, (sec3Scale (N q)) ^ (((J : ℝ) + 2) / ((q + 1 : ℕ) : ℝ)) ≤ f q) :
    IsInvSubpower (fun q ↦ sec3Scale (N q)) f := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (((J : ℝ) + 2) / ε)
  filter_upwards [eventually_ge_atTop n] with q hq
  have hnq : (n : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ q + 1)
  have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hle : ((J : ℝ) + 2) / ((q + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hqpos]
    have h' := (div_lt_iff₀ hε).mp (hn.trans_le hnq)
    linarith
  exact (Real.rpow_le_rpow_of_exponent_ge (sec3_scale_bounds (N q)).1
    (sec3_scale_bounds (N q)).2 hle).trans (h q)

/-- From a selected family `(ξ, σ)` supported on `R_chart ∩ (univ ×ˢ K'')`, extracts scales
`ℓ q → 0⁺` and fiberwise restrictions `σ_seq q` of `σ` with subpower-inverse total mass and
trace integral `O((ℓ q)^δ)` (`δ > 0`). -/
theorem sec3_extract_trace_sequence {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hTr : FractionalTraceInputs k m part)
    {K : Set (E (m + k))} (hK : IsCompact K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (coll : RecurrenceCollection τ)
    {θ s d_0 d_plus : ℝ} (hθ0 : 0 ≤ θ) (hθk : θ < k)
    (hτs : (m : ℝ) + τ < s) (hd0 : d_0 < d_plus) (hdplus : d_plus < 2 * s - (m : ℝ) - θ)
    {K' : Set (Z k m)} (hK' : IsCompact K') (hBox : BoxCount K' d_0)
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    {B_chart : ℝ} (hB_chart : 0 < B_chart)
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {C_ξ C_σ C_μ C_ν : ℝ}
    (hpos : 0 < jointSpatialMeasure ξ σ univ) (hfin : jointSpatialMeasure ξ σ univ < ⊤)
    (hsupp_R : jointSpatialMeasure ξ σ
      {p : Mat k m × Z k m | p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
        Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k p.2) ∈
          recurrenceSectionSet K τ coll (rotate Q (graphSubspace p.1)).1}ᶜ = 0)
    (hξ_supp : ξ (matBox k m B_chart)ᶜ = 0)
    (hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ)
    (hσ_supp : ∀ᵐ A ∂ξ, σ A K'ᶜ = 0 ∧ AllScaleBallBound (σ A) s C_σ)
    (hμ_ball : AllScaleBallBound (ξ.bind σ) s C_μ)
    (hν_ball : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus) C_ν)
    (h_unsign : ∀ ε > 0, ∀ᵐ p ∂(jointSpatialMeasure ξ σ), ∀ᶠ j in atTop,
      ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
        ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε)) :
    ∃ (ℓ : ℕ → ℝ) (_ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (_ : Tendsto ℓ atTop (𝓝 0))
      (E_seq : ℕ → Set (Mat k m × Z k m)) (hE_meas : ∀ q, MeasurableSet (E_seq q))
      (δ : ℝ) (_ : 0 < δ) (C_tr : ℝ) (_ : 0 < C_tr),
      let σ_seq : ℕ → ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
        fun q ↦ restrictSpatialKernel σ (E_seq q) (hE_meas q)
      IsInvSubpower ℓ (fun q ↦ (jointSpatialMeasure ξ (σ_seq q) univ).toReal) ∧
      ∀ᶠ q in atTop,
        ∫ p, hTr.trace (ξ.bind (σ_seq q)) ξ (pushPAKernel (σ_seq q)) p
          ∂(jointOutputMeasure ξ (pushPAKernel (σ_seq q))) ≤ C_tr * (ℓ q) ^ δ := by
  classical
  let Γ := jointSpatialMeasure ξ σ
  let R : Set (Mat k m × Z k m) :=
    {p | p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
      sec3Chart Q p.2 ∈ recurrenceSectionSet K τ coll (rotate Q (graphSubspace p.1)).1}
  have hR : MeasurableSet R :=
    measurableSet_recurrence_chart K hK K' hK' Q B_chart coll
  have haeR : ∀ᵐ p ∂Γ, p ∈ R := by
    rw [ae_iff]
    exact hsupp_R
  have hsd : s ≤ d_0 := sec3_source_dim_le hBox ξ σ hpos hσ_supp
  have hms : (m : ℝ) + θ < s := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs : 0 < s := by linarith
  obtain ⟨a, haτ, has⟩ := exists_rat_btwn (show τ < s - (m : ℝ) by linarith)
  have ha : 0 < (a : ℝ) := hτ0.trans_lt haτ
  let ε := min (s - (m : ℝ) - (a : ℝ)) (s - (m : ℝ) - θ) / 2
  have hmin : 0 < min (s - (m : ℝ) - (a : ℝ)) (s - (m : ℝ) - θ) :=
    lt_min (by linarith) (by linarith)
  have hε : 0 < ε := half_pos hmin
  have hgap : 0 < s - (m : ℝ) - (a : ℝ) - ε := by
    unfold ε
    linarith [min_le_left (s - (m : ℝ) - (a : ℝ)) (s - (m : ℝ) - θ)]
  have hgapθ : 0 < s - (m : ℝ) - θ - ε := by
    unfold ε
    linarith [min_le_right (s - (m : ℝ) - (a : ℝ)) (s - (m : ℝ) - θ)]
  have hεs : ε < s := by linarith
  let γ := (s + (s + (m : ℝ) - d_plus) - θ) / 2 - (m : ℝ)
  have hγ : 0 < γ := by unfold γ; linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 : ℝ) ((2 * (a : ℝ) + 1) / (2 * γ)))
  have hL2 : 2 ≤ L := by
    have hl : (2 : ℝ) < (L : ℝ) := (le_max_left _ _).trans_lt hL
    exact_mod_cast hl.le
  have hLgap : 2 * (a : ℝ) + 1 < 2 * (L : ℝ) * γ := by
    have ht := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp
      ((le_max_right _ _).trans_lt hL)
    linarith
  obtain ⟨J, n₀, C, hC, hstep⟩ :=
    sec3_select_one_block ξ σ hs hε hεs L (by omega) hfin hμ_ball hν_ball
  obtain ⟨δ, hδ, C_tr, hCtr, hdecay⟩ :=
    sec3_trace_decay hm hk part hTr hK hK' Q hθ0 hθk hB_chart hdplus ha hε
      hgap hgapθ L hL2 hLgap ξ σ hC hfin hξ_supp hξ_ball hσ_supp hμ_ball hν_ball
  let G : ℕ → Set (Mat k m × Z k m) :=
    fun N ↦ R ∩ {p | ∀ j ≥ N, sec3Unsigned ξ σ s (ε / 4) j p}
  have hG : ∀ N, MeasurableSet (G N) := by
    intro N
    refine hR.inter ?_
    refine sec3_measurable_forall (P := fun j : ℕ ↦ N ≤ j) ?_
    intro j hj
    exact sec3_measurable_unsigned ξ σ s (ε / 4) j
  have haeG : ∀ᵐ p ∂Γ, ∀ᶠ N in atTop, p ∈ G N := by
    filter_upwards [haeR, h_unsign (ε / 4) (by positivity)] with p hp hu
    obtain ⟨n, hn⟩ := eventually_atTop.1 hu
    filter_upwards [eventually_ge_atTop n] with N hN
    exact ⟨hp, fun j hj ↦ hn j (hN.trans hj)⟩
  have hpick : ∀ q : ℕ, ∃ N ≥ q + 1,
      ∃ (F : Set (Mat k m × Z k m)) (hF : MeasurableSet F),
        (sec3Scale N) ^ (((J : ℝ) + 2) / ((q + 1 : ℕ) : ℝ)) ≤ (Γ F).toReal ∧
        let σ' := restrictSpatialKernel σ F hF
        ∫ p, hTr.trace (ξ.bind σ') ξ (pushPAKernel σ') p
          ∂(jointOutputMeasure ξ (pushPAKernel σ')) ≤ C_tr * (sec3Scale N) ^ δ := by
    intro q
    let i := q + 1
    have hi : 1 ≤ i := by unfold i; omega
    let S := (coll a haτ i hi).1
    have hrec : ∀ᵐ p ∂Γ, ∃ pres ∈ S, ∀ M : ℕ, ∃ N ≥ max M pres.N₀,
        ∃ l ∈ pres.lists N, p ∈ sec3CoverEvent K Q (a : ℝ) l := by
      filter_upwards [haeR] with p hp
      exact hp.2.2.2 a haτ i hi
    obtain ⟨N, hN, l, hl, hmass⟩ :=
      sec3_choose_list Γ hpos hfin hi S (coll a haτ i hi).2
        (sec3CoverEvent K Q (a : ℝ)) G hrec haeG (max i n₀)
    have hiN := (max_le_iff.mp hN).1
    have hn₀N := (max_le_iff.mp hN).2
    have hN1 : 1 ≤ N := hi.trans hiN
    obtain ⟨D, hD, hcard, hdepths⟩ := sec3_split_list hN1 l hl
    let E₀ := G N ∩ sec3CoverEvent K Q (a : ℝ) l
    have hE₀ : MeasurableSet E₀ :=
      (hG N).inter (sec3_open_cover_event K hK Q (a : ℝ) l).measurableSet
    have hgood : ∀ p ∈ E₀, ∀ j ≥ N, sec3Unsigned ξ σ s (ε / 4) j p :=
      fun p hp ↦ hp.1.2
    obtain ⟨F, hF, hsub, hcut, hblocks⟩ :=
      sec3_select_blocks ξ σ s ε C L J n₀ hstep N hn₀N D hD E₀ hE₀ hgood
    refine ⟨N, hiN, F, hF, ?_, ?_⟩
    · exact sec3_mass_after_blocks hcard hmass hcut
    · have hcard' : (D.card : ℝ) ≤ (N : ℝ) := by
        have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        exact hcard.trans (div_le_self (Nat.cast_nonneg _) hi')
      refine hdecay N hN1 D l hD hcard' (fun iv hiv ↦ (hl.1 iv hiv).2)
        hdepths F hF ?_ ?_ hblocks
      · intro p hp
        have hpR : p ∈ R := (hsub hp).1.1
        exact ⟨hpR.1, hpR.2.1, hpR.2.2.1⟩
      · exact fun p hp ↦ (hsub hp).2
  choose N hN F hF hmass htrace using hpick
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with q hq
    exact hq.trans ((Nat.le_succ q).trans (hN q))
  refine ⟨fun q ↦ sec3Scale (N q), fun q ↦ sec3_scale_bounds (N q),
    sec3_scale_tendsto.comp hNt, F, hF, δ, hδ, C_tr, hCtr, ?_⟩
  dsimp only
  constructor
  · apply sec3_inverse_power_sequence (J := J)
    intro q
    rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply_univ]
    exact hmass q
  · exact Eventually.of_forall htrace

end SparseCovers
