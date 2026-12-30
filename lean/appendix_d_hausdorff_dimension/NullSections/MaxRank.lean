-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MinorAlgebra
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### A maximal minor along a sequence of scales

* `MaxRank.select_on_sets` keeps the first coordinate large and controls
  extensions on those same sets, given only failure of a power gain in mass.
* `MaxRank.select_det` maximizes using just the determinant and controls
  extensions on the whole space.
* `MaxRank.select_global` combines both conclusions under spatial tail bounds.
  `MaxRank.select_global_of_l1` supplies the integral version.
-/

namespace MaxRank

open MinorAlgebra

variable {k h : ℕ} {X W : Type*} [MeasurableSpace X]
  {J : ℕ → ℕ} {μ : ℕ → Measure X} {V : ℕ → W → X → Row k}

/-- The scale assumption may equally be given as convergence of the sides. -/
theorem tendsto_level_iff :
    Tendsto J atTop atTop ↔ Tendsto (fun i ↦ side (J i)) atTop (𝓝 0) := by
  refine ⟨fun hJ ↦ tendsto_side.comp hJ, fun ht ↦ tendsto_atTop.2 fun n ↦ ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (side_pos n))] with i hi
  exact le_of_not_ge (fun h ↦ (not_lt_of_ge (side_antitone h)) hi)

/-- Failure of a uniform positive power gain for the distinguished coordinate. -/
def HeadFailure (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ w,
    ENNReal.ofReal (side (J i) ^ ε) ≤ μ i {x | side (J i) ^ ε ≤ |V i w x none|}

def rows (V : ℕ → W → X → Row k) (i : ℕ) (u : Fin (h + 1) → W) (x : X) : Rows k h :=
  Matrix.of fun r ↦ V i (u r) x

/-- The two choices of the first-row test are the head itself and the constant one.
The latter imposes no condition at any of our thresholds. -/
def head (v : Row k) : ℝ := v none

def unrestricted (_ : Row k) : ℝ := 1

def largeSet (V : ℕ → W → X → Row k) (g : Row k → ℝ) (i : ℕ)
    (s : Fin h → Fin k) (u : Fin (h + 1) → W) (b : ℝ) : Set X :=
  {x | b ≤ |g (V i (u 0) x)| ∧ b ≤ |(minor (rows V i u x) s).det|}

/-- Columns are fixed before the exponent or scale is chosen. The weights may
depend on the scale, but are common to all points of the large set. -/
def Persistent (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k)
    (g : Row k → ℝ) (s : Fin h → Fin k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ u,
    ENNReal.ofReal (side (J i) ^ ε) ≤ μ i (largeSet V g i s u (side (J i) ^ ε))

variable {g : Row k → ℝ} {s : Fin h → Fin k}

/-- The actual joint level set is measurable for measurable row entries. -/
theorem measurableSet_largeSet {i : ℕ} (hv : ∀ w j, Measurable (fun x ↦ V i w x j))
    (s : Fin h → Fin k) (u : Fin (h + 1) → W) (b : ℝ) :
    MeasurableSet (largeSet V head i s u b) := by
  have hd : Measurable (fun x ↦ (minor (rows V i u x) s).det) := by
    simp_rw [Matrix.det_apply']
    refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
    refine Finset.measurable_prod _ fun c _ ↦ ?_
    exact hv (u (σ c)) (column s c)
  have hlevel {f : X → ℝ} (hf : Measurable f) : MeasurableSet {x | b ≤ |f x|} := by
    simp_rw [← Real.norm_eq_abs]
    exact measurableSet_le measurable_const hf.norm
  exact (hlevel (hv (u 0) none)).inter (hlevel hd)

theorem Persistent.injective (p : Persistent J μ V g s) : Function.Injective s := by
  intro a b hab
  by_contra hne
  obtain ⟨i, u, hu⟩ := (p 1 one_pos).exists
  have ht := Real.rpow_pos_of_pos (side_pos (J i)) (1 : ℝ)
  obtain ⟨x, _, hx⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.ofReal_pos.mpr ht).trans_le hu).ne'
  have hz : (minor (rows V i u x) s).det = 0 := by
    apply Matrix.det_zero_of_column_eq
      (show a.succ ≠ b.succ from fun e ↦ hne (Fin.succ_injective h e))
    intro r
    simp only [minor, Matrix.submatrix_apply, column, Fin.cons_succ, hab]
  rw [hz, abs_zero] at hx
  exact ht.not_ge hx

theorem Persistent.le (p : Persistent J μ V g s) : h ≤ k := by
  simpa using Fintype.card_le_of_injective s p.injective

/-- A single strictly increasing subsequence, one tuple per index and a
single threshold for the head test, the determinant and the mass. -/
theorem Persistent.subsequence (p : Persistent J μ V g s) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → Fin (h + 1) → W) (b : ℕ → ℝ), StrictMono φ ∧
      (∀ n, 0 < b n ∧ ENNReal.ofReal (b n) ≤ μ (φ n) (largeSet V g (φ n) s (u n) (b n))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, side (J (φ n)) ^ ε ≤ b n := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently
    (fun n ↦ p (e n) (by unfold e; positivity))
  choose u hu using h
  refine ⟨φ, u, fun n ↦ side (J (φ n)) ^ e n, hφ,
    fun n ↦ ⟨Real.rpow_pos_of_pos (side_pos _) _, hu n⟩, fun ε hε ↦ ?_⟩
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  exact Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) (le_of_lt hn)

structure Selection (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k)
    (g : Row k → ℝ) (s : Fin h → Fin k) : Prop where
  large : Persistent J μ V g s
  maximal : ∀ {d : ℕ} (c : Fin d → Fin k), Persistent J μ V g c → d ≤ h

theorem select (hf : HeadFailure J μ V)
    (hg : ∀ (v : Row k) (b : ℝ), b ≤ 1 → b ≤ |v none| → b ≤ |g v|) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧ Selection J μ V g s := by
  classical
  let P (d : ℕ) := ∃ c : Fin d → Fin k, Persistent J μ V g c
  have h0 : P 0 := by
    refine ⟨Fin.elim0, fun ε hε ↦ (hf ε hε).mono ?_⟩
    rintro i ⟨w, hw⟩
    refine ⟨fun _ ↦ w, hw.trans (measure_mono ?_)⟩
    intro x hx
    refine ⟨hg _ _ (Real.rpow_le_one (side_pos _).le (side_le_one _) hε.le) hx, ?_⟩
    rw [Matrix.det_fin_one]
    exact hx
  obtain ⟨c, hc⟩ := Nat.findGreatest_spec (Nat.zero_le k) h0
  exact ⟨_, hc.le, c, hc.injective, hc, fun t ht ↦ Nat.le_findGreatest (P := P) ht.le ⟨t, ht⟩⟩

/-! ### Adding a row and a column -/

private theorem column_snoc (s : Fin h → Fin k) (j : Fin k) (a : Fin (h + 1)) :
    column (Fin.snoc s j) a.castSucc = column s a := by
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · rfl
  · change column (Fin.snoc s j) b.castSucc.succ = _
    simp only [column, Fin.cons_succ, Fin.snoc_castSucc]

private theorem column_last (s : Fin h → Fin k) (j : Fin k) :
    column (Fin.snoc s j) (Fin.last (h + 1)) = some j := by
  change column (Fin.snoc s j) (Fin.last h).succ = _
  simp only [column, Fin.cons_succ, Fin.snoc_last]

omit [MeasurableSpace X] in
/-- The block matrix of `MinorAlgebra` is the next minor with the same
reindexing on both axes. In particular the sign is unchanged. -/
theorem det_snoc (V : ℕ → W → X → Row k) (i : ℕ) (u : Fin (h + 1) → W)
    (s : Fin h → Fin k) (w : W) (j : Fin k) (x : X) :
    (minor (rows V i (Fin.snoc u w) x) (Fin.snoc s j)).det =
      (extension (rows V i u x) s (V i w x) j).det := by
  let e : Fin (h + 1) ⊕ Unit ≃ Fin (h + 1 + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _)).trans finSumFinEquiv
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a b
  have hl (a : Fin (h + 1)) : e (.inl a) = a.castSucc := rfl
  have hr (a : Unit) : e (.inr a) = Fin.last (h + 1) := rfl
  cases a <;> cases b <;>
    simp [hl, hr, extension, minor, rows, column_snoc, column_last]

private theorem union_bound {ι : Type*} [Fintype ι] {ν : Measure X}
    (S : ι → Set X) {b : ℝ} (H : ∀ a, ν (S a) ≤ ENNReal.ofReal b) :
    ν (⋃ a, S a) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * b) := by
  refine (measure_iUnion_fintype_le ν S).trans ?_
  refine (Finset.sum_le_sum (fun a _ ↦ H a)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

theorem small_of_not_persistent (hn : ¬Persistent J μ V g s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ∀ u,
      μ i (largeSet V g i s u (side (J i) ^ ε)) ≤ ENNReal.ofReal (side (J i) ^ ε) := by
  obtain ⟨ε, he⟩ := not_forall.mp hn
  obtain ⟨hp, hε⟩ := not_imp.mp he
  refine ⟨ε, hp, ?_⟩
  filter_upwards [not_frequently.mp hε] with i hi u
  exact le_of_not_ge (fun hu ↦ hi ⟨u, hu⟩)

/-- Negate persistence for each column tuple, then take the minimum of
the finitely many positive exponents. The starting scale is uniform too. -/
theorem uniform_small {d : ℕ}
    (hn : ∀ c : Fin d → Fin k, ¬Persistent J μ V g c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ (c : Fin d → Fin k) (u : Fin (d + 1) → W),
      μ i (largeSet V g i c u (side (J i) ^ δ)) ≤ ENNReal.ofReal (side (J i) ^ δ) := by
  classical
  by_cases h : Nonempty (Fin d → Fin k)
  · choose ε hp he using fun c ↦ small_of_not_persistent (hn c)
    obtain ⟨c₀, _, hmin⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
    refine ⟨ε c₀, hp c₀, ?_⟩
    filter_upwards [eventually_all.mpr he] with i hi c u
    have ht := Real.rpow_le_rpow_of_exponent_ge (side_pos (J i)) (side_le_one _)
      (hmin c (Finset.mem_univ _))
    have hsub : largeSet V g i c u (side (J i) ^ ε c₀) ⊆
        largeSet V g i c u (side (J i) ^ ε c) :=
      fun _ hx ↦ ⟨ht.trans hx.1, ht.trans hx.2⟩
    exact (measure_mono hsub).trans ((hi c u).trans (ENNReal.ofReal_le_ofReal ht))
  exact ⟨1, one_pos, Eventually.of_forall fun _ c ↦ (h ⟨c⟩).elim⟩

/-- One exceptional set per tuple and additional weight suffices for
*all* extra columns. Even the original tuple may vary after the scale is fixed. -/
def ExtensionsSmall (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k)
    (g : Row k → ℝ) (s : Fin h → Fin k) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop, ∀ (u : Fin (h + 1) → W) (w : W),
    ∃ E : Set X, MeasurableSet E ∧ μ i E ≤ ENNReal.ofReal (side (J i) ^ κ) ∧
      ∀ x ∉ E, side (J i) ^ κ ≤ |g (V i (u 0) x)| →
        ∀ j, |(extension (rows V i u x) s (V i w x) j).det| ≤ side (J i) ^ κ

theorem Selection.extensions (p : Selection J μ V g s) (hJ : Tendsto J atTop atTop) :
    ExtensionsSmall J μ V g s := by
  obtain ⟨δ, hδ, hu⟩ := uniform_small (d := h + 1)
    (fun c hc ↦ (Nat.not_succ_le_self h) (p.maximal c hc))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hu, hJ.eventually (absorb_constant (C := (k : ℝ)) (half_lt_self hδ))]
    with i hi hc u w
  let B (j : Fin k) := largeSet V g i (Fin.snoc s j) (Fin.snoc u w) (side (J i) ^ δ)
  refine ⟨toMeasurable (μ i) (⋃ j, B j), measurableSet_toMeasurable _ _, ?_, ?_⟩
  · have hB := union_bound (ν := μ i) B
      (fun j ↦ hi (Fin.snoc s j) (Fin.snoc u w))
    rw [Fintype.card_fin] at hB
    rw [measure_toMeasurable]
    exact hB.trans (ENNReal.ofReal_le_ofReal hc)
  intro x hx hx₀ j
  have ht := Real.rpow_le_rpow_of_exponent_ge (side_pos (J i)) (side_le_one _) (half_le_self hδ.le)
  by_contra! he
  refine hx (subset_toMeasurable (μ i) (⋃ j, B j) ?_)
  refine mem_iUnion.mpr ⟨j, ?_⟩
  simp only [B, largeSet, mem_ofPred_eq, Fin.snoc_apply_zero, det_snoc]
  exact ⟨ht.trans hx₀, ht.trans he.le⟩

/-- With only head failure, the extension estimate holds wherever the
first row passes the head test, in particular on the selected large sets. -/
theorem select_head (hJ : Tendsto J atTop atTop) (hf : HeadFailure J μ V) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧
      Selection J μ V head s ∧ ExtensionsSmall J μ V head s := by
  obtain ⟨h, hk, s, hs, p⟩ := select (g := head) hf (fun _ _ _ hv ↦ hv)
  exact ⟨h, hk, s, hs, p, p.extensions hJ⟩

/-- A subsequence formulation using the same sets for all lower bounds.
Only the exceptional sets depend on the additional weight. -/
theorem select_on_sets (hJ : Tendsto J atTop atTop) (hf : HeadFailure J μ V) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧ Selection J μ V head s ∧
      ∃ (φ : ℕ → ℕ) (u : ℕ → Fin (h + 1) → W) (S : ℕ → Set X) (κ : ℝ),
        StrictMono φ ∧ 0 < κ ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ENNReal.ofReal (side (J (φ n)) ^ ε) ≤ μ (φ n) (S n) ∧
          ∀ x ∈ S n, side (J (φ n)) ^ ε ≤ |V (φ n) (u n 0) x none| ∧
            side (J (φ n)) ^ ε ≤ |(minor (rows V (φ n) (u n) x) s).det|) ∧
        ∀ᶠ n in atTop, ∀ w, ∃ E : Set X, MeasurableSet E ∧
          μ (φ n) E ≤ ENNReal.ofReal (side (J (φ n)) ^ κ) ∧
          ∀ x ∈ S n, x ∉ E → ∀ j,
            |(extension (rows V (φ n) (u n) x) s (V (φ n) w x) j).det| ≤ side (J (φ n)) ^ κ := by
  obtain ⟨h, hk, s, hs, p, κ, hκ, he⟩ := select_head hJ hf
  obtain ⟨φ, u, b, hφ, hb, hslow⟩ := p.large.subsequence
  refine ⟨h, hk, s, hs, p, φ, u, fun n ↦ largeSet V head (φ n) s (u n) (b n),
    κ, hφ, hκ, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hslow ε hε] with n hn
    exact ⟨(ENNReal.ofReal_le_ofReal hn).trans (hb n).2,
      fun x hx ↦ ⟨hn.trans hx.1, hn.trans hx.2⟩⟩
  · filter_upwards [hφ.tendsto_atTop.eventually he, hslow κ hκ] with n hn hkn w
    obtain ⟨E, hm, hE, hp⟩ := hn (u n) w
    exact ⟨E, hm, hE, fun x hx hxe ↦ hp x hxe (hkn.trans hx.1)⟩

/-- A global extension estimate. The starting scale and the exponent are
uniform in the entire tuple of old weights, the extra weight and the column. -/
def GlobalExtensions (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k)
    (s : Fin h → Fin k) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop, ∀ (u : Fin (h + 1) → W) (w : W),
    ∃ E : Set X, MeasurableSet E ∧ μ i E ≤ ENNReal.ofReal (side (J i) ^ κ) ∧
      ∀ x ∉ E, ∀ j, |(extension (rows V i u x) s (V i w x) j).det| ≤ side (J i) ^ κ

theorem select_det (hJ : Tendsto J atTop atTop) (hf : HeadFailure J μ V) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧
      Selection J μ V unrestricted s ∧ GlobalExtensions J μ V s := by
  obtain ⟨h, hk, s, hs, p⟩ := select (g := unrestricted) hf
    (fun _ _ hb _ ↦ by simpa only [unrestricted, abs_one] using hb)
  obtain ⟨κ, hκ, he⟩ := p.extensions hJ
  refine ⟨h, hk, s, hs, p, κ, hκ, ?_⟩
  filter_upwards [he] with i hi u w
  obtain ⟨E, hm, hE, he'⟩ := hi u w
  refine ⟨E, hm, hE, fun x hx ↦ he' x hx ?_⟩
  rw [unrestricted, abs_one]
  exact Real.rpow_le_one (side_pos _).le (side_le_one _) hκ.le

/-! ### Passing between the determinant alone and the joint lower bounds -/

/-- At any fixed inverse power, each spatial entry exceeds the cutoff
on a set of power-small mass, uniformly in the weight. -/
def SpatialTails (J : ℕ → ℕ) (μ : ℕ → Measure X) (V : ℕ → W → X → Row k) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop, ∀ w j,
    μ i {x | side (J i) ^ (-a) < |V i w x (some j)|} ≤ ENNReal.ofReal (side (J i) ^ a)

private theorem abs_minor_le (A : Rows k h) (s : Fin h → Fin k) {b M : ℝ}
    (hh : ∀ r, |A r none| ≤ b) (ht : ∀ r c, |A r (some (s c))| ≤ M) :
    |(minor A s).det| ≤ ((h + 1 : ℕ) : ℝ) * (b * (h.factorial * M ^ h)) := by
  rw [Matrix.det_succ_column_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (h + 1), b * (h.factorial * M ^ h) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine mul_le_mul (hh r) (MinorAlgebra.abs_det_le _ ?_) (abs_nonneg _)
        ((abs_nonneg _).trans (hh r))
      intro a c
      simpa only [minor, Matrix.submatrix_apply, column, Fin.cons_succ, id_eq]
        using ht (r.succAbove a) c
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [MeasurableSpace X] in
private theorem swap_det (V : ℕ → W → X → Row k) (i : ℕ)
    (u : Fin (h + 1) → W) (s : Fin h → Fin k) (x : X) (r : Fin (h + 1)) :
    |(minor (rows V i (u ∘ Equiv.swap 0 r) x) s).det| = |(minor (rows V i u x) s).det| :=
  Matrix.abs_det_submatrix_equiv_equiv (Equiv.swap 0 r) (Equiv.refl _) (minor (rows V i u x) s)

/-- The expansion down column zero forces some head to be large unless
a spatial entry exceeds the cutoff. Swap that row to the first position.
The finite union permits a different swap at different points. -/
private theorem mass_bound (V : ℕ → W → X → Row k) (i : ℕ) (s : Fin h → Fin k)
    (u : Fin (h + 1) → W) {ν : Measure X} {b M B D : ℝ}
    (hb : b ≤ B) (hD : ((h + 1 : ℕ) : ℝ) * (b * (h.factorial * M ^ h)) < B)
    (hh : ∀ v, ν (largeSet V head i s v b) ≤ ENNReal.ofReal D)
    (ht : ∀ w j, ν {x | M < |V i w x (some j)|} ≤ ENNReal.ofReal D) :
    ν (largeSet V unrestricted i s u B) ≤
      ENNReal.ofReal ((Fintype.card (Fin (h + 1) × Option (Fin h)) : ℝ) * D) := by
  let S : Fin (h + 1) × Option (Fin h) → Set X
    | (r, none) => largeSet V head i s (u ∘ Equiv.swap 0 r) b
    | (r, some c) => {x | M < |V i (u r) x (some (s c))|}
  refine (measure_mono (t := ⋃ a, S a) ?_).trans (union_bound S ?_)
  · intro x hx
    by_contra hx'
    have hn (r : Fin (h + 1)) (c : Option (Fin h)) : x ∉ S (r, c) :=
      fun ha ↦ hx' (mem_iUnion.mpr ⟨(r, c), ha⟩)
    apply hD.not_ge
    refine hx.2.trans (abs_minor_le _ _ (fun r ↦ ?_) (fun r c ↦ ?_))
    · apply le_of_not_ge
      intro hr
      apply hn r none
      change b ≤ |V i (u (Equiv.swap 0 r 0)) x none| ∧
        b ≤ |(minor (rows V i (u ∘ Equiv.swap 0 r) x) s).det|
      rw [Equiv.swap_apply_left, swap_det]
      exact ⟨hr, hb.trans hx.2⟩
    · exact le_of_not_gt (hn r (some c))
  · rintro ⟨r, _ | c⟩
    · exact hh _
    · exact ht _ _

private theorem absorb_strict (hJ : Tendsto J atTop atTop) {a b : ℝ} (C : ℝ) (h : b < a) :
    ∀ᶠ i in atTop, C * side (J i) ^ a < side (J i) ^ b := by
  filter_upwards [hJ.eventually (absorb_constant (C := C + 1) h)] with i hi
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one C)
    (Real.rpow_pos_of_pos (side_pos _) _)) hi

/-- Spatial control makes the extra head condition free, without assuming
that any particular one of the original rows is large in the head. -/
theorem Persistent.with_head (p : Persistent J μ V unrestricted s)
    (hJ : Tendsto J atTop atTop) (ht : SpatialTails J μ V) : Persistent J μ V head s := by
  by_contra hn
  obtain ⟨ε, hε, he⟩ := small_of_not_persistent hn
  let δ := ε / ((h : ℝ) + 2)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ * ((h : ℝ) + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hde : δ ≤ ε := by nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) h)]
  have hgap : δ / 2 < ε + -δ * (h : ℝ) := by linarith
  have hd' := half_pos hd
  have hdet := absorb_strict hJ (((h + 1 : ℕ) : ℝ) * h.factorial) hgap
  have hmass := absorb_strict hJ (Fintype.card (Fin (h + 1) × Option (Fin h)) : ℝ)
    (half_lt_self hd)
  obtain ⟨i, ⟨u, hu⟩, hi, hti, hdi, hmi⟩ :=
    ((p _ hd').and_eventually (he.and ((ht _ hd).and (hdet.and hmass)))).exists
  have h1 := Real.rpow_le_rpow_of_exponent_ge (side_pos (J i)) (side_le_one _) hde
  have h2 := Real.rpow_le_rpow_of_exponent_ge (side_pos (J i)) (side_le_one _) (half_le_self hd.le)
  apply ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (side_pos _) _)).mpr hmi).not_ge
  refine hu.trans (mass_bound V i s u (h1.trans h2) ?_
    (fun v ↦ (hi v).trans (ENNReal.ofReal_le_ofReal h1)) hti)
  rw [Real.rpow_add (side_pos _), Real.rpow_mul (side_pos _).le, Real.rpow_natCast] at hdi
  convert hdi using 1
  ring

/-- The global conclusion in the paper. It applies on the entire space,
including points away from the selected sets. -/
theorem select_global (hJ : Tendsto J atTop atTop) (hf : HeadFailure J μ V)
    (ht : SpatialTails J μ V) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧
      Selection J μ V unrestricted s ∧ Selection J μ V head s ∧ GlobalExtensions J μ V s := by
  obtain ⟨h, hk, s, hs, p, he⟩ := select_det hJ hf
  refine ⟨h, hk, s, hs, p, ⟨p.large.with_head hJ ht, ?_⟩, he⟩
  intro d c hc
  apply p.maximal c
  intro ε hε
  apply (hc ε hε).mono
  rintro i ⟨u, hu⟩
  refine ⟨u, hu.trans (measure_mono fun x hx ↦ ⟨?_, hx.2⟩)⟩
  rw [unrestricted, abs_one]
  exact Real.rpow_le_one (side_pos _).le (side_le_one _) hε.le

/-! ### From integral estimates to mass estimates -/

/-- Uniform subpower bound on the second moment. -/
def SlowSquare (J : ℕ → ℕ) (μ : ℕ → Measure X) (f : ℕ → W → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ w,
    Integrable (fun x ↦ f i w x ^ 2) (μ i) ∧
      (∫ x, f i w x ^ 2 ∂μ i) ≤ side (J i) ^ (-ε)

theorem SlowSquare.of_slow {f : ℕ → W → X → ℝ} {K : ℕ → ℝ} (hK : Slow J K)
    (hb : ∀ᶠ i in atTop, ∀ w, Integrable (fun x ↦ f i w x ^ 2) (μ i) ∧
      (∫ x, f i w x ^ 2 ∂μ i) ≤ K i) : SlowSquare J μ f := by
  intro ε hε
  filter_upwards [hb, hK ε hε] with i hi hc w
  exact ⟨(hi w).1, (hi w).2.trans ((le_abs_self _).trans hc)⟩

variable [∀ i, IsFiniteMeasure (μ i)]

theorem spatialTails_of_sq
    (hs : ∀ j, SlowSquare J μ (fun i w x ↦ V i w x (some j))) : SpatialTails J μ V := by
  intro a ha
  filter_upwards [eventually_all.mpr (fun j ↦ hs j a ha)] with i hi w j
  have ht := side_pos (J i)
  have hB := Real.rpow_pos_of_pos ht (-a)
  obtain ⟨hint, hsq⟩ := hi j w
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _))
    hint ((side (J i) ^ (-a)) ^ 2)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg ht.le _)]
  refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left
    (hm.trans (hsq.trans_eq ?_)) (sq_pos_of_pos hB))
  · intro x hx
    exact (pow_le_pow_left₀ hB.le (le_of_lt hx) 2).trans_eq (sq_abs _)
  · rw [sq, mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]

/-- A threshold split with the quadratic Young bound on the upper tail.
Using a measurable hull allows arbitrary representatives of the functions. -/
theorem integral_abs_split {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hint : Integrable (fun x ↦ f x ^ 2) ν) :
    (∫ x, |f x| ∂ν) ≤ b * ν.real univ + a * (∫ x, f x ^ 2 ∂ν) +
      a⁻¹ * ν.real {x | b ≤ |f x|} := by
  let S := toMeasurable ν {x | b ≤ |f x|}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hc := integrable_const (μ := ν) b
  have hq := hint.const_mul a
  have hi := (integrable_const (μ := ν) a⁻¹).indicator hS
  calc
    _ ≤ ∫ x, b + a * f x ^ 2 + S.indicator (fun _ ↦ a⁻¹) x ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ abs_nonneg _))
        ((hc.add hq).add hi) (ae_of_all _ (fun x ↦ ?_))
      change |f x| ≤ b + a * f x ^ 2 + S.indicator (fun _ ↦ a⁻¹) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have h := sq_nonneg (a * |f x| - 1)
        rw [sub_sq, mul_pow, sq_abs] at h
        apply le_of_mul_le_mul_left _ ha
        rw [mul_add, mul_inv_cancel₀ ha.ne']
        nlinarith [mul_nonneg ha.le hb, mul_nonneg ha.le (abs_nonneg (f x))]
      rw [indicator_of_notMem hx, add_zero]
      have h : |f x| ≤ b := le_of_not_ge fun he ↦ hx (subset_toMeasurable ν _ he)
      exact h.trans (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _)))
    _ = _ := by
      have hsum : Integrable (fun x ↦ b + a * f x ^ 2) ν := hc.add hq
      rw [integral_add hsum hi, integral_add hc hq, integral_const,
        integral_const_mul, integral_indicator_const _ hS, smul_eq_mul, smul_eq_mul]
      simp only [S, measureReal_def, measure_toMeasurable, mul_comm]

private theorem product_le {t a b c A : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hA : A ≤ t ^ b) (hc : c ≤ a + b) : t ^ a * A ≤ t ^ c := by
  refine (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg ht.le _)).trans ?_
  rw [← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' hc

/-- Failure of a positive power bound for the absolute integral gives the
simultaneous lower bounds on amplitude and mass. Total mass may grow slowly. -/
theorem headFailure_of_l1 (hJ : Tendsto J atTop atTop)
    (hm : Slow J (fun i ↦ (μ i).real univ))
    (hs : SlowSquare J μ (fun i w x ↦ V i w x none))
    (hf : ¬∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ w,
      (∫ x, |V i w x none| ∂μ i) ≤ side (J i) ^ c) : HeadFailure J μ V := by
  intro ε hε
  by_contra hn
  have h4 : 0 < ε / 4 := by positivity
  apply hf
  refine ⟨ε / 8, by positivity, ?_⟩
  filter_upwards [not_frequently.mp hn, hm _ h4, hs _ h4,
    hJ.eventually (absorb_constant (C := 3) (show ε / 8 < ε / 4 by linarith))]
      with i hi hmi hsi hc w
  obtain ⟨hint, hsq⟩ := hsi w
  have ht := side_pos (J i)
  have ht' := side_le_one (J i)
  have hb := (Real.rpow_pos_of_pos ht ε).le
  have hsmall : (μ i).real {x | side (J i) ^ ε ≤ |V i w x none|} ≤ side (J i) ^ ε :=
    ENNReal.toReal_le_of_le_ofReal hb (le_of_not_ge fun h ↦ hi ⟨w, h⟩)
  refine (integral_abs_split (Real.rpow_pos_of_pos ht (ε / 2)) hb hint).trans
    (le_trans ?_ hc)
  rw [← Real.rpow_neg ht.le]
  have h1 := product_le ht ht' ((le_abs_self _).trans hmi)
    (show ε / 4 ≤ ε + -(ε / 4) by linarith)
  have h2 := product_le ht ht' hsq (show ε / 4 ≤ ε / 2 + -(ε / 4) by linarith)
  have h3 := product_le ht ht' hsmall (show ε / 4 ≤ -(ε / 2) + ε by linarith)
  linarith only [h1, h2, h3]

/-- The integral form. A slow second moment for each of the finitely many
coordinates supplies both the initial mass and the spatial tail estimates. -/
theorem select_global_of_l1 (hJ : Tendsto J atTop atTop)
    (hm : Slow J (fun i ↦ (μ i).real univ))
    (hs : ∀ j, SlowSquare J μ (fun i w x ↦ V i w x j))
    (hf : ¬∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ w,
      (∫ x, |V i w x none| ∂μ i) ≤ side (J i) ^ c) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧
      Selection J μ V unrestricted s ∧ Selection J μ V head s ∧ GlobalExtensions J μ V s :=
  select_global hJ (headFailure_of_l1 hJ hm (hs none) hf)
    (spatialTails_of_sq fun j ↦ hs (some j))

end MaxRank

end NullSections
