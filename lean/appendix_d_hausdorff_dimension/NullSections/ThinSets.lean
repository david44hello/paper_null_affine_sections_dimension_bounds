-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MomentAssemble
public import NullSections.TraceInduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### A common exceptional set for localized extension minors -/

namespace ThinSets

open MinorAlgebra NormalMoments TraceInduction MomentAssemble

variable {k m h l : ℕ} {A : Set (E k)} {B R δ : ℝ}
  (g : PlaneGrid A B R) (φ : Weight k m)

theorem measurable_weight (q : E k) (γ : Fin l → Fin k) :
    Measurable (weight g Prod.fst φ.val q γ) := by
  have hc : Measurable (cellWeight g Prod.fst φ.val q) :=
    ((measurable_const.indicator (g.measurableSet_cell q)).comp measurable_fst).mul φ.property.1
  unfold weight
  refine hc.mul (Finset.measurable_prod _ fun i _ ↦ ?_)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (γ i)).continuous.comp
    (continuous_fst.sub continuous_const)).div_const R).measurable

theorem abs_weight_le_one (q : E k) (γ : Fin l → Fin k) (z : Z k m) :
    |weight g Prod.fst φ.val q γ z| ≤ 1 :=
  (abs_weight_le g Prod.fst φ.val q γ z).trans (φ.property.2 z)

/-- The test for a cell and an ordered word is itself an admissible row weight. -/
def localizedWeight (q : E k) (γ : Fin l → Fin k) : Weight k m :=
  ⟨weight g Prod.fst φ.val q γ, measurable_weight g φ q γ, abs_weight_le_one g φ q γ⟩

theorem weight_eq_zero (q : E k) (γ : Fin l → Fin k) {z : Z k m} (hz : z.1 ∉ g.cell q) :
    weight g Prod.fst φ.val q γ z = 0 := by
  simp [weight, cellWeight, Set.indicator_of_notMem hz]

theorem support_weight (q : E k) (γ : Fin l → Fin k) :
    Function.support (weight g Prod.fst φ.val q γ) ⊆ Prod.fst ⁻¹' g.cell q :=
  fun _ hz ↦ by_contra fun hn ↦ hz (weight_eq_zero g φ q γ hn)

theorem dist_le_of_weight_ne_zero (q : E k) (γ : Fin l → Fin k) (z : Z k m)
    (hz : weight g Prod.fst φ.val q γ z ≠ 0) : dist z.1 q ≤ R :=
  (Metric.mem_ball.mp (g.cell_subset_ball q (support_weight g φ q γ hz))).le

theorem norm_sub_le_of_weight_ne_zero (q : E k) (γ : Fin l → Fin k) (z : Z k m)
    (hz : weight g Prod.fst φ.val q γ z ≠ 0) : ‖z.1 - q‖ ≤ R := by
  rw [← dist_eq_norm]
  exact dist_le_of_weight_ne_zero g φ q γ z hz

/-- Include the empty word, which gives the unmodified cell restriction. -/
private theorem card_words (k D : ℕ) :
    (Fintype.card (Σ l : Fin (D + 1), Fin l.val → Fin k) : ℝ) = wordCount k D := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Nat.cast_sum,
    Nat.cast_pow, wordCount, ← Fin.sum_univ_eq_sum_range]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- One exceptional set per center and word suffices for all columns. The grid
already carries the radius and cardinality bounds needed for this estimate. -/
theorem exists_smallExtensions (T : X → (Z k m → ℝ) →ₗ[ℝ] ℝ)
    (u : Fin (h + 1) → Weight k m) (s : Fin h → Fin k) (D : ℕ)
    (hext : ∀ w : Weight k m, ∃ S : Set X, MeasurableSet S ∧ μ.real S ≤ δ ∧
      ∀ x ∉ S, ∀ j, |(extension (momentRows (T x) Prod.fst (fun a ↦ (u a).val)) s
        (momentRow (T x) Prod.fst w.val) j).det| ≤ δ) :
    ∃ S : Set X, MeasurableSet S ∧
      μ.real S ≤ wordCount k D * (3 * B) ^ k * δ * R ^ (-(k : ℝ)) ∧
      ∀ x ∉ S, SmallExtensions g (T x) Prod.fst φ.val (fun a ↦ (u a).val) s D δ := by
  classical
  choose bad hm hmass hgood using hext
  have hδ : 0 ≤ δ := measureReal_nonneg.trans (hmass φ)
  let I := (Σ l : Fin (D + 1), Fin l.val → Fin k) × ↥g.centers
  let W (a : I) := localizedWeight g φ a.2.val a.1.2
  refine ⟨⋃ a, bad (W a), MeasurableSet.iUnion (fun a ↦ hm (W a)), ?_, ?_⟩
  · calc
      _ ≤ ∑ a : I, μ.real (bad (W a)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : I, δ := Finset.sum_le_sum fun a _ ↦ hmass (W a)
      _ = wordCount k D * g.centers.card * δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold I
        rw [Fintype.card_prod, Nat.cast_mul, card_words, Fintype.card_coe]
      _ ≤ wordCount k D * ((3 * B) ^ k * R ^ (-(k : ℝ))) * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left g.card_le (wordCount_nonneg k D)) hδ
      _ = _ := by ring
  · intro x hx q hq l hl γ j _
    let a : I := (⟨⟨l, Nat.lt_succ_of_le hl⟩, γ⟩, ⟨q, hq⟩)
    exact hgood (W a) x (fun hbad ↦ hx (mem_iUnion.mpr ⟨a, hbad⟩)) j

variable {C : ClassOf k m} {z : ℝ} {r : DeepChain C z}
  {V : ℕ → Weight k m → Tests k m → Row k} {s : Fin h → Fin k}

/-- Apply the estimate at a given index of a deep chain. Only the identification
of the rows at this index is needed. -/
theorem exists_smallExtensions_at (i : ℕ) (T : Tests k m → (Z k m → ℝ) →ₗ[ℝ] ℝ)
    (hV : ∀ w x, V i w x = momentRow (T x) Prod.fst w.val)
    (u : Fin (h + 1) → Weight k m) (D : ℕ) (hδ : 0 ≤ δ)
    (hext : ∀ w, ∃ S : Set (Tests k m), MeasurableSet S ∧ (r.Q i).tests S ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ S, ∀ j, |(extension (MaxRank.rows V i u x) s (V i w x) j).det| ≤ δ) :
    ∃ S : Set (Tests k m), MeasurableSet S ∧
      (r.Q i).tests.real S ≤ wordCount k D * (3 * B) ^ k * δ * R ^ (-(k : ℝ)) ∧
      ∀ x ∉ S, SmallExtensions g (T x) Prod.fst φ.val (fun a ↦ (u a).val) s D δ := by
  apply exists_smallExtensions g φ T u s D
  intro w
  obtain ⟨S, hm, hmass, hgood⟩ := hext w
  refine ⟨S, hm, ENNReal.toReal_le_of_le_ofReal hδ hmass, fun x hx j ↦ ?_⟩
  simpa only [MaxRank.rows, hV, momentRows] using hgood x hx j

/-- The same exponent and starting index work for every closed-ball grid,
degree and choice of weights, even when these are chosen after the index. -/
theorem of_globalExtensions
    (hext : MaxRank.GlobalExtensions r.level (fun i ↦ (r.Q i).tests) V s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
      ∀ (T : Tests k m → (Z k m → ℝ) →ₗ[ℝ] ℝ),
      (∀ w x, V i w x = momentRow (T x) Prod.fst w.val) →
      ∀ (B R : ℝ) (g : PlaneGrid (Metric.closedBall (0 : E k) B) B R)
        (φ : Weight k m) (u : Fin (h + 1) → Weight k m) (D : ℕ),
      ∃ S : Set (Tests k m), MeasurableSet S ∧
        (r.Q i).tests.real S ≤
          wordCount k D * (3 * B) ^ k * side (r.level i) ^ κ * R ^ (-(k : ℝ)) ∧
        ∀ x ∉ S, SmallExtensions g (T x) Prod.fst φ.val (fun a ↦ (u a).val) s D
          (side (r.level i) ^ κ) := by
  obtain ⟨κ, hκ, h⟩ := hext
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h] with i hi T hV B R g φ u D
  exact exists_smallExtensions_at g φ i T hV u D
    (Real.rpow_pos_of_pos (side_pos _) κ).le (hi u)

end ThinSets

end NullSections
