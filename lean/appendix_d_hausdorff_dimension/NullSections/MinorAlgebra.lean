-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Interpolation in a minor containing the first coordinate -/

namespace MinorAlgebra

open scoped Matrix InnerProductSpace

variable {k h : ℕ}

/-- The first coordinate is indexed by `none` and the spatial ones by `some j`. -/
abbrev Row (k : ℕ) := Option (Fin k) → ℝ

abbrev Rows (k h : ℕ) := Matrix (Fin (h + 1)) (Option (Fin k)) ℝ

/-- The selected columns, starting with the first coordinate. -/
def column (s : Fin h → Fin k) : Fin (h + 1) → Option (Fin k) :=
  Fin.cons none (fun i ↦ some (s i))

variable (V : Rows k h) (s : Fin h → Fin k) (W : Row k)

def minor : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  V.submatrix id (column s)

/-- Append the extra row and column last, fixing the sign of the determinant. -/
def extension (j : Fin k) :
    Matrix (Fin (h + 1) ⊕ Unit) (Fin (h + 1) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (minor V s) (Matrix.of fun r _ ↦ V r (some j))
    (Matrix.of fun _ i ↦ W (column s i)) (Matrix.of fun _ _ ↦ W (some j))

def coeff : Fin (h + 1) → ℝ :=
  (W ∘ column s) ᵥ* (minor V s)⁻¹

def interpolate : Row k := coeff V s W ᵥ* V

def rowSpan : Submodule ℝ (Row k) := Submodule.span ℝ (range V.row)

theorem vecMul_mem (a : Fin (h + 1) → ℝ) : a ᵥ* V ∈ rowSpan V := by
  rw [rowSpan, ← range_vecMulLinear]
  exact ⟨a, rfl⟩

theorem interpolate_mem : interpolate V s W ∈ rowSpan V :=
  vecMul_mem V (coeff V s W)

/-- Prescribe arbitrary values on the selected columns. -/
theorem solve_column (hB : (minor V s).det ≠ 0) (t : Fin (h + 1) → ℝ) (i : Fin (h + 1)) :
    ((t ᵥ* (minor V s)⁻¹) ᵥ* V) (column s i) = t i := by
  change ((t ᵥ* (minor V s)⁻¹) ᵥ* minor V s) i = t i
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.vecMul_one]

/-- The interpolation solves every selected equation exactly. -/
theorem interpolate_column (hB : (minor V s).det ≠ 0) (i : Fin (h + 1)) :
    interpolate V s W (column s i) = W (column s i) :=
  solve_column V s hB (W ∘ column s) i

theorem interpolate_eq_of_mem (hB : (minor V s).det ≠ 0) (hW : W ∈ rowSpan V) :
    interpolate V s W = W := by
  rw [rowSpan, ← range_vecMulLinear] at hW
  obtain ⟨a, rfl⟩ := hW
  change ((a ᵥ* minor V s) ᵥ* (minor V s)⁻¹) ᵥ* V = a ᵥ* V
  rw [Matrix.vecMul_vecMul a, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.vecMul_one]

theorem interpolate_head (hB : (minor V s).det ≠ 0) :
    interpolate V s W none = W none :=
  interpolate_column V s W hB 0

theorem interpolate_selected (hB : (minor V s).det ≠ 0) (i : Fin h) :
    interpolate V s W (some (s i)) = W (some (s i)) := by
  simpa [column] using interpolate_column V s W hB i.succ

/-- The scalar Schur complement is the signed coordinate error. -/
theorem det_extension (hB : (minor V s).det ≠ 0) (j : Fin k) :
    (extension V s W j).det =
      (minor V s).det * (W (some j) - interpolate V s W (some j)) := by
  let _ := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hB)
  rw [extension, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (n := Unit)]
  rfl

theorem error_eq_det_div (hB : (minor V s).det ≠ 0) (j : Fin k) :
    W (some j) - interpolate V s W (some j) =
      (extension V s W j).det / (minor V s).det := by
  rw [det_extension V s W hB, mul_div_cancel_left₀ _ hB]

variable {L δ : ℝ}

/-- Only unselected columns need an extension estimate. -/
theorem abs_error_le (hL : 0 < L) (hB : L ≤ |(minor V s).det|) (hδ : 0 ≤ δ)
    (hext : ∀ j ∉ range s, |(extension V s W j).det| ≤ δ) (j : Fin k) :
    |W (some j) - interpolate V s W (some j)| ≤ δ / L := by
  have hne := abs_pos.mp (hL.trans_le hB)
  by_cases hj : j ∈ range s
  · obtain ⟨i, rfl⟩ := hj
    rw [interpolate_selected V s W hne, sub_self, abs_zero]
    exact div_nonneg hδ hL.le
  rw [error_eq_det_div V s W hne, abs_div]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hL hB).trans
    (div_le_div_of_nonneg_right (hext j hj) hL.le)

/-! ### The affine slice and its normal equations -/

def homogeneous (a : ℝ) (z : E k) : Row k := fun i ↦ i.elim a (fun j ↦ z j)

def tail : Row k →ₗ[ℝ] E k where
  toFun X := WithLp.toLp 2 (fun j ↦ X (some j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tail_apply (X : Row k) (j : Fin k) : tail X j = X (some j) := rfl

@[simp] theorem homogeneous_eta (X : Row k) : homogeneous (X none) (tail X) = X := by
  funext i
  cases i <;> rfl

/-- Positions whose lifts with head one belong to the span of the chosen rows. -/
def positions : AffineSubspace ℝ (E k) where
  carrier := {z | homogeneous 1 z ∈ rowSpan V}
  smul_vsub_vadd_mem' c z₁ z₂ z₃ h₁ h₂ h₃ := by
    change homogeneous 1 (c • (z₁ - z₂) + z₃) ∈ rowSpan V
    have eq : homogeneous 1 (c • (z₁ - z₂) + z₃) =
        c • (homogeneous 1 z₁ - homogeneous 1 z₂) + homogeneous 1 z₃ := by
      funext i
      cases i with
      | none => simp [homogeneous]
      | some j => rfl
    rw [eq]
    exact (rowSpan V).add_mem ((rowSpan V).smul_mem c ((rowSpan V).sub_mem h₁ h₂)) h₃

theorem tail_mem_positions {X : Row k} (hX : X ∈ rowSpan V) (h1 : X none = 1) :
    tail X ∈ positions V := by
  change homogeneous 1 (tail X) ∈ rowSpan V
  rw [← h1, homogeneous_eta]
  exact hX

/-- Interpolating the first basis vector supplies a normalized span element. -/
theorem positions_nonempty (hB : (minor V s).det ≠ 0) :
    (positions V : Set (E k)).Nonempty :=
  ⟨_, tail_mem_positions V (interpolate_mem V s (homogeneous 1 0))
    (interpolate_head V s (homogeneous 1 0) hB)⟩

theorem mem_direction_iff (hne : (positions V : Set (E k)).Nonempty) (z : E k) :
    z ∈ (positions V).direction ↔ homogeneous 0 z ∈ rowSpan V := by
  obtain ⟨p, hp⟩ := hne
  rw [← AffineSubspace.vadd_mem_iff_mem_direction z hp]
  change homogeneous 1 (z + p) ∈ rowSpan V ↔ _
  have eq : homogeneous 1 (z + p) = homogeneous 0 z + homogeneous 1 p := by
    funext i
    cases i with
    | none => simp [homogeneous]
    | some j => rfl
  rw [eq, (rowSpan V).add_mem_iff_left (show homogeneous 1 p ∈ rowSpan V from hp)]

/-- Restriction to the selected spatial coordinates gives coordinates on the direction. -/
def directionCoordinates : (positions V).direction →ₗ[ℝ] (Fin h → ℝ) where
  toFun z i := z.val (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem directionCoordinates_bijective (hB : (minor V s).det ≠ 0) :
    Function.Bijective (directionCoordinates V s) := by
  have hne := positions_nonempty V s hB
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    have hX := (mem_direction_iff V hne z.val).mp z.property
    have h0 : homogeneous 0 z.val ∘ column s = 0 := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · rw [Function.comp_apply, column, Fin.cons_succ]
        exact congrFun hz j
    have hx := interpolate_eq_of_mem V s _ hB hX
    rw [interpolate, coeff, h0, Matrix.zero_vecMul, Matrix.zero_vecMul] at hx
    apply Subtype.ext
    ext j
    exact (congrFun hx (some j)).symm
  · intro u
    let t : Fin (h + 1) → ℝ := Fin.cons 0 u
    let X := (t ᵥ* (minor V s)⁻¹) ᵥ* V
    have h0 : X none = 0 := solve_column V s hB t 0
    have hz : tail X ∈ (positions V).direction := by
      rw [mem_direction_iff V hne, ← h0, homogeneous_eta]
      exact vecMul_mem V _
    refine ⟨⟨tail X, hz⟩, ?_⟩
    funext i
    change X (some (s i)) = u i
    simpa only [column, Fin.cons_succ, t] using solve_column V s hB t i.succ

/-- The slice is an affine `h`-plane, including the case `h = 0`. -/
theorem finrank_direction (hB : (minor V s).det ≠ 0) :
    Module.finrank ℝ (positions V).direction = h := by
  let e := LinearEquiv.ofBijective _ (directionCoordinates_bijective V s hB)
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

variable {v : E k} {C : ℝ}

/-- Add a multiple of one fixed lift to reach the slice. This works even for
vectors with zero head, for which division by the head is unavailable. -/
theorem normal_on_span (hne : (positions V : Set (E k)).Nonempty)
    (hC : ∀ z ∈ positions V, ⟪v, z⟫_ℝ = C) {X : Row k} (hX : X ∈ rowSpan V) :
    ⟪v, tail X⟫_ℝ = C * X none := by
  obtain ⟨p, hp⟩ := hne
  have hP : homogeneous 1 p ∈ rowSpan V := hp
  have hY := (rowSpan V).add_mem hX ((rowSpan V).smul_mem (1 - X none) hP)
  have h1 : (X + (1 - X none) • homogeneous 1 p) none = 1 := by
    change X none + (1 - X none) * 1 = 1
    ring
  have h := hC _ (tail_mem_positions V hY h1)
  have htail : tail (homogeneous 1 p) = p := by ext j; rfl
  rw [map_add, map_smul, htail, inner_add_right, real_inner_smul_right, hC p hp] at h
  linarith

theorem normal_on_row (hB : (minor V s).det ≠ 0)
    (hC : ∀ z ∈ positions V, ⟪v, z⟫_ℝ = C) (r : Fin (h + 1)) :
    ⟪v, tail (V r)⟫_ℝ = C * V r none :=
  normal_on_span V (positions_nonempty V s hB) hC
    (Submodule.subset_span (show V r ∈ range V.row from ⟨r, rfl⟩))

/-- The first coordinate cancels exactly before taking any absolute values. -/
theorem normal_error_eq (hB : (minor V s).det ≠ 0)
    (hC : ∀ z ∈ positions V, ⟪v, z⟫_ℝ = C) :
    ⟪v, tail W⟫_ℝ - C * W none = ⟪v, tail W - tail (interpolate V s W)⟫_ℝ := by
  rw [inner_sub_right,
    normal_on_span V (positions_nonempty V s hB) hC (interpolate_mem V s W),
    interpolate_head V s W hB]

/-- A unit normal contributes at most one copy of the error per spatial
coordinate. The estimate is independent of the affine constant `C`. -/
theorem normal_bound (hL : 0 < L) (hB : L ≤ |(minor V s).det|) (hδ : 0 ≤ δ)
    (hext : ∀ j ∉ range s, |(extension V s W j).det| ≤ δ) (hv : ‖v‖ = 1)
    (hC : ∀ z ∈ positions V, ⟪v, z⟫_ℝ = C) :
    |⟪v, tail W⟫_ℝ - C * W none| ≤ k * δ / L := by
  rw [normal_error_eq V s W (abs_pos.mp (hL.trans_le hB)) hC,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, δ / L := by
      apply Finset.sum_le_sum
      intro j _
      have hj : |v j| ≤ 1 := by
        simpa [Real.norm_eq_abs, hv] using PiLp.norm_apply_le v j
      change |(W (some j) - interpolate V s W (some j)) * v j| ≤ δ / L
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hj).trans
        (abs_error_le V s W hL hB hδ hext j)
    _ = k * δ / L := by simp [mul_div_assoc]

/-- A geometric normal gives the common affine value by evaluation at any point. -/
theorem normal_bound_of_orthogonal (hL : 0 < L) (hB : L ≤ |(minor V s).det|) (hδ : 0 ≤ δ)
    (hext : ∀ j ∉ range s, |(extension V s W j).det| ≤ δ) (hv : ‖v‖ = 1)
    (hperp : v ∈ (positions V).directionᗮ) {p : E k} (hp : p ∈ positions V) :
    |⟪v, tail W⟫_ℝ - ⟪v, p⟫_ℝ * W none| ≤ k * δ / L := by
  refine normal_bound V s W hL hB hδ hext hv fun z hz ↦ ?_
  rw [← sub_eq_zero, ← inner_sub_right]
  exact (Submodule.mem_orthogonal' _ _).mp hperp _ (AffineSubspace.vsub_mem_direction hz hp)

/-! ### Moment rows of a linear functional -/

section Moments

variable {α : Type*} (T : (α → ℝ) →ₗ[ℝ] ℝ) (y : α → E k)
  (u : Fin (h + 1) → α → ℝ) (w : α → ℝ)

/-- The moments of a weight against the constant and coordinate functions. -/
def momentRow : Row k :=
  homogeneous (T w) (WithLp.toLp 2 fun j ↦ T (fun x ↦ y x j * w x))

def momentRows : Rows k h := Matrix.of fun r ↦ momentRow T y (u r)

theorem inner_momentRow (v : E k) :
    ⟪v, tail (momentRow T y w)⟫_ℝ = T (fun x ↦ ⟪v, y x⟫_ℝ * w x) := by
  have hf : (fun x ↦ ⟪v, y x⟫_ℝ * w x) =
      ∑ j, v j • (fun x ↦ y x j * w x) := by
    funext x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change y x j * v j * w x = v j * (y x j * w x)
    ring
  rw [hf, map_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The moment estimate for an additional weight, with no dependence on `|C|`. -/
theorem moment_normal_bound (s : Fin h → Fin k) (hL : 0 < L)
    (hB : L ≤ |(minor (momentRows T y u) s).det|) (hδ : 0 ≤ δ)
    (hext : ∀ j ∉ range s, |(extension (momentRows T y u) s (momentRow T y w) j).det| ≤ δ)
    (hv : ‖v‖ = 1) (hC : ∀ z ∈ positions (momentRows T y u), ⟪v, z⟫_ℝ = C) :
    |T (fun x ↦ ⟪v, y x⟫_ℝ * w x) - C * T w| ≤ k * δ / L := by
  rw [← inner_momentRow]
  exact normal_bound (momentRows T y u) s (momentRow T y w) hL hB hδ hext hv hC

end Moments

/-! ### Entrywise inverse bounds -/

/-- The Leibniz expansion has `n!` summands with `n` bounded factors each. -/
theorem abs_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (n.factorial : ℝ) * M ^ n := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), M ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin n, M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hA (σ i) i)
        _ = M ^ n := by simp
    _ = (n.factorial : ℝ) * M ^ n := by simp [Fintype.card_perm]

/-- Cramer's cofactor formula, with the row and column deleted in transposed order. -/
theorem abs_inv_entry (B : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ) (i j : Fin (h + 1)) :
    |B⁻¹ i j| = |(B.submatrix j.succAbove i.succAbove).det| / |B.det| := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_inv, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, div_eq_inv_mul]

theorem abs_inv_entry_le (B : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ) {M : ℝ}
    (hL : 0 < L) (hB : L ≤ |B.det|) (hM : ∀ i j, |B i j| ≤ M) (i j : Fin (h + 1)) :
    |B⁻¹ i j| ≤ (h.factorial : ℝ) * M ^ h / L := by
  rw [abs_inv_entry]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hL hB).trans
    (div_le_div_of_nonneg_right (abs_det_le _ fun a b ↦ hM (j.succAbove a) (i.succAbove b)) hL.le)

theorem abs_minor_inv_entry_le {M : ℝ} (hL : 0 < L) (hB : L ≤ |(minor V s).det|)
    (hM : ∀ r j, |V r j| ≤ M) (i j : Fin (h + 1)) :
    |(minor V s)⁻¹ i j| ≤ (h.factorial : ℝ) * M ^ h / L :=
  abs_inv_entry_le _ hL hB (fun a b ↦ hM a (column s b)) i j

end MinorAlgebra

end NullSections
