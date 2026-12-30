-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.External.Tree
public import NullSections.Geometry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

private lemma measure_iUnion_eq_iSup_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℕ → Set α} (hs : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) := by
  classical
  apply le_antisymm _ (iSup_le fun n => measure_mono (subset_iUnion s n))
  let t : ℕ → Set α := fun n => ⋂ k, ⋂ (_ : n ≤ k), toMeasurable μ (s k)
  have ht_meas : ∀ n, MeasurableSet (t n) := fun n =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_toMeasurable μ (s k)
  have hs_sub_t : ∀ n, s n ⊆ t n := fun n x hx =>
    mem_iInter.mpr fun k => mem_iInter.mpr fun hnk => subset_toMeasurable μ (s k) (hs hnk hx)
  have ht_mono : Monotone t := fun i j hij x hx =>
    mem_iInter.mpr fun k => mem_iInter.mpr fun hjk =>
      mem_iInter.mp (mem_iInter.mp hx k) (hij.trans hjk)
  have ht_le : ∀ n, μ (t n) ≤ μ (s n) := fun n =>
    (measure_mono fun x hx => mem_iInter.mp (mem_iInter.mp hx n) le_rfl).trans_eq
      (measure_toMeasurable (s n))
  let d : ℕ → Set α := fun n => match n with
    | 0 => t 0
    | k + 1 => t (k + 1) \ t k
  have hd_meas : ∀ n, MeasurableSet (d n) := fun n => by
    cases n with
    | zero => exact ht_meas 0
    | succ k => exact (ht_meas (k + 1)).diff (ht_meas k)
  have hd_sub : ∀ n, d n ⊆ t n := fun n => by
    cases n with
    | zero => exact Subset.rfl
    | succ k => exact diff_subset
  have hd_disj : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    change Disjoint (d i) (d j)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · cases j with
      | zero => exact absurd hlt (Nat.not_lt_zero i)
      | succ k =>
        rw [Set.disjoint_left]
        intro x hxi hxj
        change x ∈ t (k + 1) \ t k at hxj
        exact hxj.2 (ht_mono (Nat.lt_succ_iff.mp hlt) (hd_sub i hxi))
    · cases i with
      | zero => exact absurd hlt (Nat.not_lt_zero j)
      | succ k =>
        rw [Set.disjoint_right]
        intro x hxj hxi
        change x ∈ t (k + 1) \ t k at hxi
        exact hxi.2 (ht_mono (Nat.lt_succ_iff.mp hlt) (hd_sub j hxj))
  have ht_union : ⋃ n, t n = ⋃ n, d n := by
    apply Subset.antisymm
    · intro x hx
      have hex : ∃ n, x ∈ t n := mem_iUnion.mp hx
      have hk : x ∈ t (Nat.find hex) := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨Nat.find hex, ?_⟩
      cases hkeq : Nat.find hex with
      | zero => simpa [d, hkeq] using hk
      | succ m =>
        have hlt : m < Nat.find hex := by rw [hkeq]; exact Nat.lt_succ_self m
        exact ⟨by simpa [hkeq] using hk, Nat.find_min hex hlt⟩
    · exact iUnion_mono hd_sub
  have hd_sum : ∀ N, ∑ n ∈ Finset.range (N + 1), μ (d n) = μ (t N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change μ (t k) + μ (t (k + 1) \ t k) = μ (t (k + 1))
      rw [← measure_union disjoint_sdiff_self_right ((ht_meas (k + 1)).diff (ht_meas k)),
        union_diff_cancel (ht_mono (Nat.le_succ k))]
  calc μ (⋃ n, s n)
      ≤ μ (⋃ n, t n) := measure_mono (iUnion_mono hs_sub_t)
    _ = μ (⋃ n, d n) := by rw [ht_union]
    _ = ∑' n, μ (d n) := measure_iUnion hd_disj hd_meas
    _ = ⨆ N : ℕ, ∑ n ∈ Finset.range N, μ (d n) := ENNReal.tsum_eq_iSup_nat
    _ ≤ ⨆ n, μ (s n) := by
      refine iSup_le fun N => ?_
      cases N with
      | zero => simp
      | succ k =>
        rw [hd_sum k]
        exact (ht_le k).trans (le_iSup (fun n => μ (s n)) k)

private lemma le_measure_iInter_of_antitone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {K : ℕ → Set α} (hK_meas : ∀ n, MeasurableSet (K n)) (hK_anti : Antitone K)
    {r : ℝ≥0∞} (hr : ∀ n, r ≤ μ (K n)) :
    r ≤ μ (⋂ n, K n) := by
  have hadd : ∀ {E : Set α}, MeasurableSet E → μ E + μ Eᶜ = μ univ := fun hE => by
    rw [← measure_union disjoint_compl_right hE.compl, union_compl_self]
  have hmono : Monotone (fun n => (K n)ᶜ) := fun _ _ hij =>
    compl_subset_compl.mpr (hK_anti hij)
  have hcompl_iInter : μ (⋂ n, K n)ᶜ = ⨆ n, μ (K n)ᶜ := by
    rw [compl_iInter]
    exact measure_iUnion_eq_iSup_of_monotone hmono
  have hr_le_univ : r ≤ μ univ := (hr 0).trans (measure_mono (subset_univ _))
  have hr_ne_top : r ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ univ) hr_le_univ
  have hsum : r + μ (⋂ n, K n)ᶜ ≤ μ (⋂ n, K n) + μ (⋂ n, K n)ᶜ := by
    rw [hadd (MeasurableSet.iInter hK_meas)]
    have hS_ne_top : μ (⋂ n, K n)ᶜ ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hr_ne_top, hS_ne_top⟩)
      (measure_ne_top μ univ)]
    rw [ENNReal.toReal_add hr_ne_top hS_ne_top]
    have hsub : μ (⋂ n, K n)ᶜ ≤ ENNReal.ofReal ((μ univ).toReal - r.toReal) := by
      rw [hcompl_iInter]
      refine iSup_le fun n => ?_
      have h1 : r + μ (K n)ᶜ ≤ μ univ := by
        calc r + μ (K n)ᶜ
            ≤ μ (K n) + μ (K n)ᶜ := by gcongr; exact hr n
          _ = μ univ := hadd (hK_meas n)
      have h2 := ENNReal.toReal_mono (measure_ne_top μ univ) h1
      rw [ENNReal.toReal_add hr_ne_top (measure_ne_top μ _)] at h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (K n)ᶜ)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hnonneg : 0 ≤ (μ univ).toReal - r.toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ univ) hr_le_univ)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
    rw [ENNReal.toReal_ofReal hnonneg] at h3
    linarith
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hsum

/-- An analytic set of measure above r contains a compact set of measure at least r. -/
theorem exists_compact_subset_of_analyticSet
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) {r : ℝ≥0∞} (hr : r < μ s) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧ r ≤ μ K := by
  classical
  rcases hs.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hr
  let P : (ℕ → ℕ) → ℕ → Prop := fun t n =>
    r < μ (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ t i})
  have hP0 : P (fun _ => 0) 0 := by
    have hEq : f '' {g : ℕ → ℕ | ∀ i < 0, g i ≤ 0} = s := by
      rw [← hf_range]
      ext x
      simp
    change r < μ (f '' {g : ℕ → ℕ | ∀ i < 0, g i ≤ 0})
    rwa [hEq]
  have hstep : ∀ (t : ℕ → ℕ) (n : ℕ), P t n →
      ∃ k : ℕ, P (Function.update t n k) (n + 1) := by
    intro t n ht
    let U : ℕ → Set (ℕ → ℕ) := fun k =>
      {g : ℕ → ℕ | ∀ i < n + 1, g i ≤ Function.update t n k i}
    have hU_mono : Monotone U := by
      intro j k hjk g hg i hi
      by_cases hlt : i < n
      · have hne : i ≠ n := Nat.ne_of_lt hlt
        simpa [Function.update, hne] using hg i hi
      · have heq : i = n := by omega
        subst heq
        have hgi : g i ≤ j := by simpa [Function.update] using hg i hi
        simpa [Function.update] using hgi.trans hjk
    have hU_union : ⋃ k : ℕ, f '' U k = f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ t i} := by
      rw [← image_iUnion]
      congr 1
      ext g
      simp only [mem_iUnion, mem_setOf_eq, U]
      constructor
      · rintro ⟨k, hk⟩ i hi
        have hne : i ≠ n := Nat.ne_of_lt hi
        simpa [Function.update, hne] using hk i (Nat.lt_succ_of_lt hi)
      · intro hg
        refine ⟨g n, fun i hi => ?_⟩
        by_cases hlt : i < n
        · have hne : i ≠ n := Nat.ne_of_lt hlt
          simpa [Function.update, hne] using hg i hlt
        · have heq : i = n := by omega
          subst heq
          simp [Function.update]
    have hmono : Monotone (fun k => f '' U k) := fun _ _ h => image_mono (hU_mono h)
    have hsup : r < ⨆ k : ℕ, μ (f '' U k) := by
      rw [← measure_iUnion_eq_iSup_of_monotone hmono, hU_union]
      exact ht
    exact lt_iSup_iff.mp hsup
  let aux : (n : ℕ) → {t : ℕ → ℕ // P t n} :=
    Nat.rec ⟨fun _ => 0, hP0⟩ fun n p =>
      ⟨Function.update p.1 n (Nat.find (hstep p.1 n p.2)), Nat.find_spec (hstep p.1 n p.2)⟩
  let a : ℕ → ℕ := fun n => (aux (n + 1)).1 n
  have haux_eq : ∀ n i, i < n → (aux n).1 i = a i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      by_cases hlt : i < n
      · have hne : i ≠ n := Nat.ne_of_lt hlt
        change Function.update (aux n).1 n _ i = a i
        simpa [Function.update, hne] using ih i hlt
      · have heq : i = n := by omega
        subst heq
        rfl
  have ha_lt : ∀ n : ℕ, r < μ (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ a i}) := by
    intro n
    have hEq : {g : ℕ → ℕ | ∀ i < n, g i ≤ a i} = {g : ℕ → ℕ | ∀ i < n, g i ≤ (aux n).1 i} := by
      ext g
      constructor <;> intro hg i hi
      · rw [haux_eq n i hi]; exact hg i hi
      · rw [← haux_eq n i hi]; exact hg i hi
    rw [hEq]
    exact (aux n).2
  let C : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (a i)
  have hC_compact : IsCompact C :=
    isCompact_univ_pi fun i =>
      (Finset.coe_Iic (a i) ▸ (Finset.Iic (a i)).finite_toSet).isCompact
  let K : Set X := f '' C
  refine ⟨K, hC_compact.image hf_cont, ?_, ?_⟩
  · rw [← hf_range]
    exact image_subset_range f C
  · let Kn : ℕ → Set X := fun n => closure (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ a i})
    have hKn_meas : ∀ n, MeasurableSet (Kn n) := fun _ => isClosed_closure.measurableSet
    have hKn_anti : Antitone Kn := fun m n hmn =>
      closure_mono (image_mono fun g hg i hi => hg i (lt_of_lt_of_le hi hmn))
    have hKn_ge : ∀ n, r ≤ μ (Kn n) := fun n =>
      (ha_lt n).le.trans (measure_mono subset_closure)
    have hr_le_inter : r ≤ μ (⋂ n, Kn n) :=
      le_measure_iInter_of_antitone hKn_meas hKn_anti hKn_ge
    refine hr_le_inter.trans (measure_mono ?_)
    intro x hx
    have hx_n : ∀ n : ℕ, ∃ g : ℕ → ℕ,
        (∀ i < n, g i ≤ a i) ∧ dist x (f g) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hmem : x ∈ Kn n := mem_iInter.mp hx n
      obtain ⟨y, ⟨g, hg, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨g, hg, hdist⟩
    choose g hg_le hg_dist using hx_n
    let b : ℕ → ℕ := fun i => max (a i) ((Finset.range (i + 1)).sup fun n => g n i)
    let Bbox : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (b i)
    have hBbox_compact : IsCompact Bbox :=
      isCompact_univ_pi fun i =>
        (Finset.coe_Iic (b i) ▸ (Finset.Iic (b i)).finite_toSet).isCompact
    have hg_mem : ∀ n, g n ∈ Bbox := by
      intro n i _
      change g n i ≤ b i
      by_cases hlt : i < n
      · exact (hg_le n i hlt).trans (le_max_left _ _)
      · have hle : n ≤ i := Nat.le_of_not_lt hlt
        have hmem_range : n ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        exact (Finset.le_sup (f := fun n => g n i) hmem_range).trans (le_max_right _ _)
    obtain ⟨g₀, -, φ, hφ_mono, hφ_tendsto⟩ := hBbox_compact.isSeqCompact hg_mem
    have hg₀_C : g₀ ∈ C := by
      intro i _
      change g₀ i ≤ a i
      have hcoord : Tendsto (fun k => g (φ k) i) atTop (𝓝 (g₀ i)) :=
        ((continuous_apply i).tendsto g₀).comp hφ_tendsto
      have hev : ∀ᶠ k in atTop, g (φ k) i ∈ Set.Iic (a i) := by
        refine eventually_atTop.mpr ⟨i + 1, fun k hk => ?_⟩
        have hlt : i < φ k := lt_of_lt_of_le (Nat.lt_succ_self i) (hk.trans (hφ_mono.id_le k))
        exact hg_le (φ k) i hlt
      exact (isClosed_discrete (Set.Iic (a i))).mem_of_tendsto hcoord hev
    have hfg₀_eq : f g₀ = x := by
      have h1 : Tendsto (fun k => f (g (φ k))) atTop (𝓝 (f g₀)) :=
        (hf_cont.tendsto g₀).comp hφ_tendsto
      have h2 : Tendsto (fun k => f (g (φ k))) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_comm]
        have hle : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
          have hNφ : N ≤ φ k := hk.trans (hφ_mono.id_le k)
          exact_mod_cast Nat.add_le_add_right hNφ 1
        calc dist x (f (g (φ k)))
            < 1 / ((φ k : ℝ) + 1) := hg_dist (φ k)
          _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
          _ < ε := hN
      exact tendsto_nhds_unique h1 h2
    exact ⟨g₀, hg₀_C, hfg₀_eq⟩

/-- Analytic sets are measurable up to null sets for every finite Borel measure. -/
theorem analyticSet_nullMeasurableSet_of_isFiniteMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  have happrox : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧
      μ s ≤ μ K + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    by_cases h0 : μ s = 0
    · exact ⟨∅, isCompact_empty, empty_subset s, by simp [h0]⟩
    · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hlt : μ s - ENNReal.ofReal (1 / ((n : ℝ) + 1)) < μ s :=
        ENNReal.sub_lt_self (measure_ne_top μ s) h0 hpos.ne'
      obtain ⟨K, hKc, hKs, hKr⟩ := exists_compact_subset_of_analyticSet hs hlt
      exact ⟨K, hKc, hKs, tsub_le_iff_right.mp hKr⟩
  choose K hKc hKs hKbound using happrox
  let B : Set X := ⋃ n : ℕ, K n
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun n => (hKc n).measurableSet
  have hB_sub : B ⊆ s := iUnion_subset hKs
  have hle : μ s ≤ μ B := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top μ s) (measure_ne_top μ B)]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hKnB : μ (K n) ≤ μ B := measure_mono (subset_iUnion K n)
    have h1 : μ s ≤ μ B + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (hKbound n).trans (by gcongr)
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top μ B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  have hdiff : μ (s \ B) = 0 := by
    have hcar : μ (s ∩ B) + μ (s \ B) = μ s := measure_inter_add_diff s hB_meas
    rw [inter_eq_right.mpr hB_sub] at hcar
    have hle' : μ B + μ (s \ B) ≤ μ B + 0 := by
      rw [hcar, add_zero]
      exact hle
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top μ B)).mp hle') zero_le
  refine ⟨B, hB_meas, ae_iff.mpr ?_⟩
  refine measure_mono_null (fun x hx => ?_) hdiff
  by_contra hnot
  apply hx
  constructor
  · intro hxs
    by_contra hxB
    exact hnot ⟨hxs, hxB⟩
  · intro hxB
    exact hB_sub hxB

variable {k m : ℕ}

private lemma analyticMeasurableSet_nullMeasurableSet_mat {ν : Measure (Mat k m)} [IsFiniteMeasure ν] {s : Set (Mat k m)}
    (hs : @MeasurableSet (Mat k m) (analyticMeasurableSpace (Mat k m)) s) :
    NullMeasurableSet s ν := by
  induction hs with
  | basic u hu =>
    exact @analyticSet_nullMeasurableSet_of_isFiniteMeasure (Fin m → Fin k → ℝ)
      (inferInstance : MetricSpace (Fin m → Fin k → ℝ))
      (inferInstance : MeasurableSpace (Fin m → Fin k → ℝ))
      (inferInstance : BorelSpace (Fin m → Fin k → ℝ)) ν ‹IsFiniteMeasure ν› u hu
  | empty => exact MeasurableSet.empty.nullMeasurableSet
  | compl u _ ih => exact ih.compl
  | iUnion f _ ih => exact NullMeasurableSet.iUnion ih

/-- An analytically measurable map on matrices agrees with a Borel map off a Borel null set. -/
theorem exists_borel_eq_ae_of_analyticallyMeasurable (ν : Measure (Mat k m)) [IsFiniteMeasure ν]
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    {φ : Mat k m → Y} (hφ : AnalyticallyMeasurable φ) :
    ∃ (ψ : Mat k m → Y) (M : Set (Mat k m)),
      @Measurable (Mat k m) Y _ (borel Y) ψ ∧
      MeasurableSet M ∧
      ν M = 0 ∧
      ∀ A ∉ M, ψ A = φ A := by
  classical
  obtain ⟨b, hb_count, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis Y
  haveI : Countable b := hb_count.to_subtype
  have hnm : ∀ u : b, NullMeasurableSet (φ ⁻¹' u.1) ν := by
    intro u
    have hu_borel : @MeasurableSet Y (borel Y) u.1 :=
      MeasurableSpace.measurableSet_generateFrom (hb_basis.isOpen u.2)
    exact analyticMeasurableSet_nullMeasurableSet_mat (hφ hu_borel)
  choose E hE_meas hE_ae using hnm
  let N : Set (Mat k m) := ⋃ u : b, {A | ¬ (A ∈ φ ⁻¹' u.1 ↔ A ∈ E u)}
  have hN_zero : ν N = 0 :=
    measure_iUnion_null fun u => ae_iff.mp (hE_ae u)
  let M : Set (Mat k m) := toMeasurable ν N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ N
  have hNM : N ⊆ M := subset_toMeasurable _ N
  have hM_zero : ν M = 0 :=
    (measure_toMeasurable N).trans hN_zero
  let y₀ : Y := Classical.arbitrary Y
  let ψ : Mat k m → Y := fun A => if A ∈ M then y₀ else φ A
  refine ⟨ψ, M, ?_, hM_meas, hM_zero, fun A hA => if_neg hA⟩
  have hψ_basis : ∀ u : b, MeasurableSet (ψ ⁻¹' u.1) := by
    intro u
    by_cases hy : y₀ ∈ u.1
    · have hEq : ψ ⁻¹' u.1 = M ∪ (Mᶜ ∩ E u) := by
        ext A
        by_cases hA : A ∈ M
        · simp [ψ, hA, hy]
        · have hnotN : A ∉ N := fun h => hA (hNM h)
          have hiff : φ A ∈ u.1 ↔ A ∈ E u := by
            by_contra h
            exact hnotN (mem_iUnion.mpr ⟨u, h⟩)
          simp [ψ, hA, hiff]
      rw [hEq]
      exact hM_meas.union (hM_meas.compl.inter (hE_meas u))
    · have hEq : ψ ⁻¹' u.1 = Mᶜ ∩ E u := by
        ext A
        by_cases hA : A ∈ M
        · simp [ψ, hA, hy]
        · have hnotN : A ∉ N := fun h => hA (hNM h)
          have hiff : φ A ∈ u.1 ↔ A ∈ E u := by
            by_contra h
            exact hnotN (mem_iUnion.mpr ⟨u, h⟩)
          simp [ψ, hA, hiff]
      rw [hEq]
      exact hM_meas.compl.inter (hE_meas u)
  refine measurable_generateFrom fun V hV => ?_
  have hV_eq : V = ⋃ u : {u : b // u.1 ⊆ V}, u.1.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hub, hyu, huV⟩ := hb_basis.exists_subset_of_mem_open hy hV
      exact mem_iUnion.mpr ⟨⟨⟨u, hub⟩, huV⟩, hyu⟩
    · intro hy
      obtain ⟨⟨u, huV⟩, hyu⟩ := mem_iUnion.mp hy
      exact huV hyu
  rw [hV_eq, preimage_iUnion]
  exact MeasurableSet.iUnion fun u => hψ_basis u.1

end NullSections
