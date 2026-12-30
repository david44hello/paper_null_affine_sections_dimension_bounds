-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.WeightedTrace
public import NullSections.TraceInduction
public import NullSections.TraceSetting
public import NullSections.RankGood

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Maximal minors for the weighted traces in the derivative induction

Each scale uses one time for all weights.
-/

namespace ActualRank

open TraceInduction MinorAlgebra MaxRank

variable {k m j d : ℕ} {s B M θ z : ℝ} {R : ClassOf k m}
  {r : DeepChain R z} {u : ℕ → ℝ} (hu : Window r d u) (a : Fin m) (L : List (Fin m))

/-- The extension is chosen once per test point, before specifying any weights. -/
def T (i : ℕ) (x : Tests k m) : (Z k m → ℝ) →ₗ[ℝ] ℝ :=
  ((r.Q i).exists_weightedTrace_linearMap (a :: L) (hu.pos i) x.1 x.2).choose

theorem T_apply (i : ℕ) (x : Tests k m) {w : Z k m → ℝ} (hw : Integrable w (r.Q i).avg) :
    T hu a L i x w = (r.Q i).weightedTrace w (a :: L) (u i) x.1 x.2 :=
  ((r.Q i).exists_weightedTrace_linearMap (a :: L) (hu.pos i) x.1 x.2).choose_spec w hw

/-- Only evaluations on integrable weights need to be measurable. -/
theorem measurable_T (i : ℕ) {w : Z k m → ℝ} (hw : Integrable w (r.Q i).avg) :
    Measurable (fun x ↦ T hu a L i x w) := by
  simp_rw [T_apply hu a L i _ hw]
  exact (r.Q i).measurable_weightedTrace hw (a :: L) (u i)

def V (i : ℕ) (w : Weight k m) (x : Tests k m) : Row k :=
  momentRow (T hu a L i x) Prod.fst w.val

theorem rows_V {p : ℕ} (i : ℕ) (W : Fin (p + 1) → Weight k m) (x : Tests k m) :
    rows (V hu a L) i W x = momentRows (T hu a L i x) Prod.fst (fun t ↦ (W t).val) :=
  rfl

theorem V_none (i : ℕ) (w : Weight k m) (x : Tests k m) :
    V hu a L i w x none = trace r u (a :: L) i w x :=
  T_apply hu a L i x (weight_integrable _ w)

theorem V_some (h : Setting R j s B M θ z) (i : ℕ) (w : Weight k m) (l : Fin k)
    (x : Tests k m) :
    V hu a L i w x (some l) =
      (r.Q i).weightedTrace (fun y ↦ y.1 l * w.val y) (a :: L) (u i) x.1 x.2 :=
  T_apply hu a L i x ((r.valid h.common i).integrable_coord_mul (weight_integrable _ w) l)

theorem measurable_V (h : Setting R j s B M θ z) (i : ℕ) (w : Weight k m)
    (l : Option (Fin k)) : Measurable (fun x ↦ V hu a L i w x l) := by
  cases l with
  | none => exact measurable_T hu a L i (weight_integrable _ w)
  | some l =>
    exact measurable_T hu a L i ((r.valid h.common i).integrable_coord_mul
      (weight_integrable _ w) l)

/-- Truncate to the support ball so the normalized weight is bounded everywhere. -/
def coordWeight (w : Weight k m) (l : Fin k) {Y : ℝ} (hY : 0 < Y) : Weight k m := by
  refine ⟨(Metric.closedBall (0 : Z k m) Y).indicator (fun y ↦ y.1 l * w.val y / Y), ?_, ?_⟩
  · have hc : Continuous (fun y : Z k m ↦ y.1 l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_fst
    exact ((hc.measurable.mul w.property.1).div_const Y).indicator measurableSet_closedBall
  intro y
  by_cases hy : y ∈ Metric.closedBall (0 : Z k m) Y
  · rw [indicator_of_mem hy, abs_div, abs_of_pos hY, div_le_one₀ hY, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (w.property.2 y)).trans ?_
    exact (PiLp.norm_apply_le y.1 l).trans ((norm_fst_le y).trans (by simpa using hy))
  · simp [indicator_of_notMem hy]

/-- The coordinate evaluation agrees with a bounded-weight trace at every
test point, since truncation changes the source weight only on a null set. -/
theorem V_some_normalized (h : Setting R j s B M θ z) (i : ℕ) (w : Weight k m)
    (l : Fin k) {Y : ℝ} (hY : 0 < Y) (hK : (r.Q i).K ⊆ Metric.closedBall 0 Y)
    (x : Tests k m) :
    V hu a L i w x (some l) = Y * trace r u (a :: L) i (coordWeight w l hY) x := by
  rw [V_some hu a L h, trace, ← Chart.weightedTrace_const_mul]
  apply Chart.weightedTrace_congr
  filter_upwards [show ∀ᵐ y ∂(r.Q i).avg, y ∈ (r.Q i).K from
    ae_iff.mpr (r.valid h.common i).avg_on_K] with y hy
  simp only [coordWeight, indicator_of_mem (hK hy), mul_div_cancel₀ _ hY.ne']

/-- The slow radius in the setting costs its square in each spatial second
moment. The trace estimate is uniform in the normalized weight at each scale. -/
theorem slowSquare_V (h : Setting R j s B M θ z)
    (hsq : SlowSquare r.level (fun i ↦ (r.Q i).tests) (trace r u (a :: L))) :
    ∀ l, SlowSquare r.level (fun i ↦ (r.Q i).tests) (fun i w x ↦ V hu a L i w x l) := by
  rintro (_ | l)
  · simp_rw [V_none]
    exact hsq
  obtain ⟨Y, hY, hK⟩ := h.radius r
  intro ε hε
  filter_upwards [hK, (hY.mul hY) _ (half_pos hε), hsq _ (half_pos hε)] with i hi hy ht w
  have hp : 0 < Y i := zero_lt_one.trans_le hi.1
  obtain ⟨hint, hle⟩ := ht (coordWeight w l hp)
  simp_rw [V_some_normalized hu a L h i w l hp hi.2, mul_pow]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hyy : Y i ^ 2 ≤ side (r.level i) ^ (-(ε / 2)) := by
    rw [sq]
    exact (le_abs_self _).trans hy
  refine (mul_le_mul hyy hle (integral_nonneg fun _ ↦ sq_nonneg _)
    (Real.rpow_nonneg (side_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (side_pos _), ← neg_add, add_halves]

variable (P : ℕ → Set (Tests k m)) (G : ℕ → Weight k m → Tests k m → ℝ)

/-- The conclusion of `MaxRank.select_good_of_l1` for the actual moment rows.
The global extension bound still runs over the original sequence. -/
abbrev Good (c : ℝ) : Prop :=
  ∃ p ≤ k, ∃ σ : Fin p → Fin k, Function.Injective σ ∧
    Selection r.level (fun i ↦ (r.Q i).tests) (V hu a L) unrestricted σ ∧
    Selection r.level (fun i ↦ (r.Q i).tests) (V hu a L) head σ ∧
    GlobalExtensions r.level (fun i ↦ (r.Q i).tests) (V hu a L) σ ∧
    ∃ (φ : ℕ → ℕ) (W : ℕ → Fin (p + 1) → Weight k m) (S : ℕ → Set (Tests k m))
      (b A : ℕ → ℝ),
      StrictMono φ ∧ Slow (r.level ∘ φ) (fun n ↦ (b n)⁻¹) ∧ Slow (r.level ∘ φ) A ∧
      ∀ n, 0 < b n ∧ 1 ≤ A n ∧ A n = (b n)⁻¹ ∧
        MeasurableSet (S n) ∧ S n ⊆ P (φ n) ∧ ENNReal.ofReal (b n) ≤ (r.Q (φ n)).tests (S n) ∧
        ∀ x ∈ S n, b n ≤ |V hu a L (φ n) (W n 0) x none| ∧
          b n ≤ |(minor (rows (V hu a L) (φ n) (W n) x) σ).det| ∧
          ∀ t, |trace r u L (φ n) (W n t) x| ≤ side (r.level (φ n)) ^ (c / 2) ∧
            G (φ n) (W n t) x ≤ A n

variable {P G}

/-- Use any specified exponent witnessing the previous gain. -/
theorem select_good_at (h : Setting R j s B M θ z) {c : ℝ} (hc : 0 < c)
    (hprev : ∀ᶠ i in atTop, ∀ w : Weight k m,
      (∫ x, |trace r u L i w x| ∂(r.Q i).tests) ≤ side (r.level i) ^ c)
    (hfail : ¬ Gain r u (a :: L))
    (hPm : ∀ i, MeasurableSet (P i)) (hP : ∀ i, ∀ᵐ x ∂(r.Q i).tests, x ∈ P i)
    (hGm : ∀ i w, Measurable (G i w)) (hG : SlowSquare r.level (fun i ↦ (r.Q i).tests) G)
    (hV : ∀ l, SlowSquare r.level (fun i ↦ (r.Q i).tests) (fun i w x ↦ V hu a L i w x l)) :
    Good hu a L P G c := by
  refine MaxRank.select_good_of_l1 (V := V hu a L) (F := trace r u L)
    r.tendsto_level (h.mass r) hV ?_ (measurable_V hu a L h)
    (fun i w ↦ (r.Q i).measurable_weightedTrace (weight_integrable _ w) L (u i))
    hc ?_ hGm hG P hPm hP
  · simp_rw [V_none]
    exact hfail
  · filter_upwards [hprev] with i hi w
    exact ⟨((r.Q i).integrable_weightedTrace (weight_integrable _ w) L (hu.pos i)).abs, hi w⟩

/-- A failed induction step selects good sets with both maximality properties. -/
theorem select_good_of_l1 (h : Setting R j s B M θ z)
    (hprev : Gain r u L) (hfail : ¬ Gain r u (a :: L))
    (hPm : ∀ i, MeasurableSet (P i)) (hP : ∀ i, ∀ᵐ x ∂(r.Q i).tests, x ∈ P i)
    (hGm : ∀ i w, Measurable (G i w)) (hG : SlowSquare r.level (fun i ↦ (r.Q i).tests) G)
    (hV : ∀ l, SlowSquare r.level (fun i ↦ (r.Q i).tests) (fun i w x ↦ V hu a L i w x l)) :
    ∃ c : ℝ, 0 < c ∧ Good hu a L P G c := by
  obtain ⟨c, hc, hbound⟩ := hprev
  exact ⟨c, hc, select_good_at hu a L h hc hbound hfail hPm hP hGm hG hV⟩

/-- It suffices to control the new trace uniformly over bounded source weights. -/
theorem select_good_of_trace (h : Setting R j s B M θ z)
    (hprev : Gain r u L) (hfail : ¬ Gain r u (a :: L))
    (hPm : ∀ i, MeasurableSet (P i)) (hP : ∀ i, ∀ᵐ x ∂(r.Q i).tests, x ∈ P i)
    (hGm : ∀ i w, Measurable (G i w)) (hG : SlowSquare r.level (fun i ↦ (r.Q i).tests) G)
    (hsq : SlowSquare r.level (fun i ↦ (r.Q i).tests) (trace r u (a :: L))) :
    ∃ c : ℝ, 0 < c ∧ Good hu a L P G c :=
  select_good_of_l1 hu a L h hprev hfail hPm hP hGm hG (slowSquare_V hu a L h hsq)

end ActualRank

end NullSections
