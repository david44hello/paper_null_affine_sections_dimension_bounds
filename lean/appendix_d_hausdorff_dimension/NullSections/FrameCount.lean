-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.Targets

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections
namespace Frame

variable {k m : ℕ}

/-! ### Same-level cell counts for the two changes of variables in Corollary 4.2

Work in units of one dyadic side throughout. Before applying the reciprocal
widths, an orthogonal change of rows preserves the Euclidean diameter. Each
row then costs a factor of order the reciprocal of its own width. -/

private lemma cell_coord_le {n : ℕ} {a b : ℝ}
    (h : ⌊(2 : ℝ) ^ n * a⌋ = ⌊(2 : ℝ) ^ n * b⌋) :
    |(2 : ℝ) ^ n * (a - b)| ≤ 1 := by
  have ha := Int.floor_eq_iff.mp h
  rw [mul_sub, abs_le]
  constructor <;> linarith [Int.floor_le ((2 : ℝ) ^ n * b), Int.lt_floor_add_one ((2 : ℝ) ^ n * b)]

private lemma shear_coord_le {B : ℝ} {A : Mat k m} (hA : A ∈ matBox k m B)
    {n : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)} {x y : Z k m}
    (hx : x ∈ spatialCube n q) (hy : y ∈ spatialCube n q) (i : Fin m) :
    |(2 : ℝ) ^ n * (PA A x i - PA A y i)| ≤ 1 + k * |B| := by
  have he : spatialCell n x = spatialCell n y := hx.trans hy.symm
  change |(2 : ℝ) ^ n * ((x.2 i - ∑ j, A i j * x.1 j) -
      (y.2 i - ∑ j, A i j * y.1 j))| ≤ _
  rw [sub_sub_sub_comm, mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (abs_sub _ _).trans (add_le_add (cell_coord_le (congrFun (congrArg Prod.snd he) i)) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin k, |B| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_sub, mul_left_comm, abs_mul]
      exact (mul_le_mul ((hA i j).trans (le_abs_self B))
        (cell_coord_le (congrFun (congrArg Prod.fst he) j)) (abs_nonneg _) (abs_nonneg _)).trans
        (mul_one _).le
    _ = _ := by simp

private lemma scaling_coord (L : Frame k m) (v : E m) (i : Fin m) :
    Matrix.toEuclideanLin L.scaling v i = (L.width i)⁻¹ * orthIso L.orth v i := by
  rw [scaling, Matrix.toLpLin_mul_same]
  exact Matrix.mulVec_diagonal (fun j ↦ (L.width j)⁻¹) (orthIso L.orth v) i

private lemma scaled_coord_le (L : Frame k m) {D : ℝ} (hD : 0 ≤ D)
    {n : ℕ} {u v : E m} (h : ∀ i, |(2 : ℝ) ^ n * (u i - v i)| ≤ D)
    (i : Fin m) (hi : 0 < L.width i) :
    |(2 : ℝ) ^ n * Matrix.toEuclideanLin L.scaling u i -
      (2 : ℝ) ^ n * Matrix.toEuclideanLin L.scaling v i| ≤ √m * D / L.width i := by
  let z : E m := (2 : ℝ) ^ n • (u - v)
  have hz : ‖z‖ ≤ √m * D := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hD, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _j : Fin m, D ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [Real.norm_eq_abs]
        exact h j
      _ = _ := by simp
  have hrot : |orthIso L.orth z i| ≤ √m * D := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((orthIso L.orth).norm_map z ▸ hz)
  have he : Matrix.toEuclideanLin L.scaling z i =
      (2 : ℝ) ^ n * Matrix.toEuclideanLin L.scaling u i -
      (2 : ℝ) ^ n * Matrix.toEuclideanLin L.scaling v i := by
    unfold z
    rw [map_smul, map_sub, ← mul_sub]
    rfl
  rw [← he, scaling_coord, abs_mul, abs_inv, abs_of_pos hi, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hrot (by positivity)

private lemma mem_row {a b r : ℝ} (h : |b - a| ≤ r) :
    ⌊b⌋ ∈ Finset.Icc ⌊a - r⌋ ⌊a + r⌋ := by
  rw [abs_le] at h
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩

private lemma row_card_le (a : ℝ) {R w : ℝ} (hR : 0 ≤ R) (hw : 0 < w ∧ w ≤ 1) :
    ((Finset.Icc ⌊a - R / w⌋ ⌊a + R / w⌋).card : ℝ) ≤ (2 * R + 2) / w := by
  have hr := div_nonneg hR hw.1.le
  have hle : ⌊a - R / w⌋ ≤ ⌊a + R / w⌋ := Int.floor_mono (by linarith)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  calc
    _ ≤ 2 * (R / w) + 2 := by
      linarith [Int.floor_le (a + R / w), Int.lt_floor_add_one (a - R / w)]
    _ ≤ _ := by
      rw [le_div_iff₀ hw.1, add_mul, mul_assoc, div_mul_cancel₀ _ hw.1.ne']
      linarith [hw.2]

/-- Count vertical indices by a product of integer intervals around any one image point. -/
private lemma vertical_count (L : Frame k m) (hw : ∀ i, 0 < L.width i ∧ L.width i ≤ 1)
    (n : ℕ) {α : Type} (s : Set α) (f : α → E m) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |(2 : ℝ) ^ n * (f x i - f y i)| ≤ D) :
    let t := (fun x ↦ outputCell n (Matrix.toEuclideanLin L.scaling (f x))) '' s
    t.Finite ∧ (t.ncard : ℝ) ≤ (2 * (√m * D) + 2) ^ m / L.H := by
  have hH : 0 < L.H := Finset.prod_pos fun i _ ↦ (hw i).1
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp only [image_empty, finite_empty, ncard_empty, Nat.cast_zero, true_and]
    positivity
  intro t
  let R := √m * D
  let a := fun i ↦ (2 : ℝ) ^ n * Matrix.toEuclideanLin L.scaling (f y) i
  let S := fun i ↦ Finset.Icc ⌊a i - R / L.width i⌋ ⌊a i + R / L.width i⌋
  let T := Fintype.piFinset S
  have hsub : t ⊆ (T : Set (Fin m → ℤ)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Fintype.mem_piFinset.mpr fun i ↦
      mem_row (L.scaled_coord_le hD (hd x hx y hy) i (hw i).1)
  refine ⟨T.finite_toSet.subset hsub, ?_⟩
  calc
    (t.ncard : ℝ) ≤ (T.card : ℝ) := by
      rw [← Set.ncard_coe_finset]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub T.finite_toSet)
    _ = ∏ i, ((S i).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i, (2 * R + 2) / L.width i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        fun i _ ↦ row_card_le (a i) (by unfold R; positivity) (hw i)
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl

/-- The number of output indices hit by one output cube under the row scaling.
This bound is independent of the center and of the horizontal dimension. -/
theorem outputCell_image_card_le (L : Frame k m) (hw : ∀ i, 0 < L.width i ∧ L.width i ≤ 1)
    (n : ℕ) (q : Fin m → ℤ) :
    let t := (fun u ↦ outputCell n (Matrix.toEuclideanLin L.scaling u)) '' outputCube n q
    t.Finite ∧ (t.ncard : ℝ) ≤ (2 * √m + 2) ^ m / L.H := by
  simpa only [id_eq, mul_one] using
    L.vertical_count hw n (outputCube n q) id zero_le_one
      (fun _ hx _ hy i ↦ cell_coord_le (congrFun (hx.trans hy.symm) i))

/-- The shear and row scaling preserve the horizontal cell index, so only
the vertical indices contribute to the count. -/
theorem spatialCell_image_card_le (L : Frame k m) (hw : ∀ i, 0 < L.width i ∧ L.width i ≤ 1)
    {B : ℝ} (hA : L.center ∈ matBox k m B) (n : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    let t := (fun x : Z k m ↦ spatialCell n
      (x.1, Matrix.toEuclideanLin L.scaling (PA L.center x))) '' spatialCube n q
    t.Finite ∧ (t.ncard : ℝ) ≤ (2 * (√m * (1 + k * |B|)) + 2) ^ m / L.H := by
  intro t
  let V := (fun x ↦ outputCell n (Matrix.toEuclideanLin L.scaling (PA L.center x))) ''
    spatialCube n q
  have hv : V.Finite ∧ (V.ncard : ℝ) ≤ (2 * (√m * (1 + k * |B|)) + 2) ^ m / L.H :=
    L.vertical_count hw n (spatialCube n q) (PA L.center) (by positivity)
      (fun _ hx _ hy ↦ shear_coord_le hA hx hy)
  have he : t = Prod.mk q.1 '' V := by
    unfold V
    rw [Set.image_image]
    refine Set.image_congr fun x hx ↦ ?_
    have hfst := congrArg Prod.fst (show spatialCell n x = q from hx)
    exact Prod.ext hfst rfl
  rw [he]
  exact ⟨hv.1.image _, (Nat.cast_le.mpr (Set.ncard_image_le hv.1)).trans hv.2⟩

/-- Corollary 4.2. One constant works for both cell counts, uniformly over
the level, the original cubes, and all frames satisfying the indicated bounds. -/
theorem cell_image_card_le (k m : ℕ) (B : ℝ) :
    ∃ C > 0, ∀ (L : Frame k m), (∀ i, 0 < L.width i ∧ L.width i ≤ 1) →
      L.center ∈ matBox k m B → ∀ n : ℕ,
      (∀ q, let t := spatialCell n '' ((fun x : Z k m ↦
          (x.1, Matrix.toEuclideanLin L.scaling (PA L.center x))) '' spatialCube n q)
        t.Finite ∧ (t.ncard : ℝ) ≤ C / L.H) ∧
      (∀ q, let t := outputCell n '' (Matrix.toEuclideanLin L.scaling '' outputCube n q)
        t.Finite ∧ (t.ncard : ℝ) ≤ C / L.H) := by
  refine ⟨(2 * (√m * (1 + k * |B|)) + 2) ^ m, by positivity, ?_⟩
  intro L hw hA n
  constructor
  · intro q
    simpa only [Set.image_image] using L.spatialCell_image_card_le hw hA n q
  · intro q
    rw [Set.image_image]
    obtain ⟨hf, hc⟩ := L.outputCell_image_card_le hw n q
    refine ⟨hf, hc.trans ?_⟩
    have hH : 0 < L.H := Finset.prod_pos fun i _ ↦ (hw i).1
    have hs : √m ≤ √m * (1 + k * |B|) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    gcongr

end Frame
end NullSections
