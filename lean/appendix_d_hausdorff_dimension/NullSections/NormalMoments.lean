-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MinorAlgebra
public import NullSections.MomentGain
public import NullSections.PlaneGrid

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Normal moments on a grid of cells

At a fixed sample, the minor estimates apply to ordered coordinate products.
Expanding against a normal uses one term per word, including the empty word.
The normal may depend on the sample and on the center.
-/

namespace NormalMoments

open MinorAlgebra Metric EuclideanGeometry
open scoped InnerProductSpace

variable {α : Type*} {k h D l : ℕ} {A : Set (E k)} {B R L δ K : ℝ}
  (g : PlaneGrid A B R) (T : (α → ℝ) →ₗ[ℝ] ℝ) (y : α → E k) (φ : α → ℝ)

/-- Restrict a weight on the source by the cell containing its image. -/
def cellWeight (q : E k) (x : α) : ℝ :=
  (g.cell q).indicator (fun _ ↦ (1 : ℝ)) (y x) * φ x

/-- The ordered list of coordinates may repeat indices. -/
def weight (q : E k) (γ : Fin l → Fin k) (x : α) : ℝ :=
  cellWeight g y φ q x * ∏ i, (y x - q) (γ i) / R

/-- All normalized coordinate products are bounded by one on their own cells. -/
theorem abs_weight_le (q : E k) (γ : Fin l → Fin k) (x : α) :
    |weight g y φ q γ x| ≤ |φ x| := by
  by_cases hx : y x ∈ g.cell q
  · have hdist : ‖y x - q‖ < R := by
      rw [← dist_eq_norm]
      exact g.cell_subset_ball q hx
    rw [weight, cellWeight, Set.indicator_of_mem hx, one_mul, abs_mul, Finset.abs_prod]
    refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_)
    rw [abs_div, abs_of_pos g.radius_pos, div_le_one₀ g.radius_pos]
    exact (PiLp.norm_apply_le (y x - q) (γ i)).trans hdist.le
  · simp [weight, cellWeight, Set.indicator_of_notMem hx]

/-- The total absolute moment through degree D at a single center. -/
def momentSum (D : ℕ) (q : E k) : ℝ :=
  ∑ l ∈ Finset.range (D + 1), ∑ γ : Fin l → Fin k, |T (weight g y φ q γ)|

/-- Powers in one direction, prior to applying the linear functional. -/
def directionalWeight (q v : E k) (l : ℕ) (x : α) : ℝ :=
  cellWeight g y φ q x * (⟪v, y x - q⟫_ℝ / R) ^ l

theorem sum_zero (v : E k → E k) (hsupp : Function.support φ ⊆ y ⁻¹' A) :
    ∑ q ∈ g.centers, T (directionalWeight g y φ q (v q) 0) = T φ := by
  rw [← map_sum]
  congr 1
  funext x
  simp only [Finset.sum_apply, directionalWeight, pow_zero, mul_one, cellWeight,
    ← Finset.sum_mul, g.sum_indicator_cell]
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [Set.indicator_of_mem (show y x ∈ A from hsupp hx), one_mul]

/-- Each ordered word contributes the product of its coordinates of the normal. -/
def coefficient (v : E k) (γ : Fin l → Fin k) : ℝ := ∏ i, v (γ i)

theorem abs_coefficient_le {v : E k} (hv : ‖v‖ ≤ 1) (γ : Fin l → Fin k) :
    |coefficient v γ| ≤ 1 := by
  rw [coefficient, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v (γ i)).trans hv

/-- Ordered expansion of a power of a linear form, independently of the grid. -/
theorem directionalPower_eq_sum (v z : E k) (R : ℝ) (l : ℕ) :
    (⟪v, z⟫_ℝ / R) ^ l =
      ∑ γ : Fin l → Fin k, coefficient v γ * ∏ i, z (γ i) / R := by
  have hdot : ⟪v, z⟫_ℝ / R = ∑ j, v j * (z j / R) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, Fintype.sum_pow]
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.prod_mul_distrib

theorem directionalWeight_eq_sum (q v : E k) (l : ℕ) :
    directionalWeight g y φ q v l =
      ∑ γ : Fin l → Fin k, coefficient v γ • weight g y φ q γ := by
  funext x
  rw [directionalWeight, directionalPower_eq_sum, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, weight, mul_left_comm]

/-- Also used with the functional giving the error in the normal relation. -/
theorem abs_directional_le (q : E k) {v : E k} (hv : ‖v‖ ≤ 1) (l : ℕ) :
    |T (directionalWeight g y φ q v l)| ≤
      ∑ γ : Fin l → Fin k, |T (weight g y φ q γ)| := by
  rw [directionalWeight_eq_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_coefficient_le hv γ)

theorem abs_directional_le_momentSum (q : E k) {v : E k} (hv : ‖v‖ ≤ 1) (hl : l ≤ D) :
    |T (directionalWeight g y φ q v l)| ≤ momentSum g T y φ D q := by
  refine (abs_directional_le g T y φ q hv l).trans ?_
  exact Finset.single_le_sum (f := fun n ↦ ∑ γ : Fin n → Fin k, |T (weight g y φ q γ)|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

/-! ### The normal pointing from the plane to the center -/

variable (F : AffineSubspace ℝ (E k)) [Nonempty F]

/-- At points of the plane this is zero. Only off the plane do we need a unit normal. -/
def outward (q : E k) : E k :=
  NormedSpace.normalize (q - (orthogonalProjection F q : E k))

theorem norm_outward_le (q : E k) : ‖outward F q‖ ≤ 1 := by
  unfold outward
  by_cases hq : q - (orthogonalProjection F q : E k) = 0
  · simp [hq]
  · exact (NormedSpace.norm_normalize hq).le

theorem outward_spec (q : E k) (hd : 0 < infDist q F) :
    ‖outward F q‖ = 1 ∧ outward F q ∈ F.directionᗮ ∧
      ∀ z ∈ F, ⟪outward F q, z⟫_ℝ = ⟪outward F q, q⟫_ℝ - infDist q F := by
  let p : E k := orthogonalProjection F q
  have hp : p ∈ F := (orthogonalProjection F q).property
  have hdist : ‖q - p‖ = infDist q F := by
    rw [← dist_eq_norm]
    exact dist_orthogonalProjection_eq_infDist F q
  have hne : q - p ≠ 0 := norm_pos_iff.mp (hd.trans_eq hdist.symm)
  have hperp : outward F q ∈ F.directionᗮ :=
    F.directionᗮ.smul_mem _ (vsub_orthogonalProjection_mem_direction_orthogonal F q)
  refine ⟨NormedSpace.norm_normalize hne, hperp, fun z hz ↦ ?_⟩
  have heq : ⟪outward F q, z⟫_ℝ = ⟪outward F q, p⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_right]
    exact (Submodule.mem_orthogonal' _ _).mp hperp _ (AffineSubspace.vsub_mem_direction hz hp)
  have hinner : ⟪outward F q, q - p⟫_ℝ = infDist q F := by
    rw [← hdist]
    change ⟪‖q - p‖⁻¹ • (q - p), q - p⟫_ℝ = ‖q - p‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
  rw [inner_sub_right] at hinner
  rw [heq, ← hinner, sub_sub_cancel]

/-! ### Recurrence from extension minors -/

/-- Error in the affine normal relation as a linear functional of the weight. -/
def normalError (v : E k) (C : ℝ) : (α → ℝ) →ₗ[ℝ] ℝ :=
  T.comp (LinearMap.mul ℝ (α → ℝ) (fun x ↦ ⟪v, y x⟫_ℝ)) - C • T

theorem normalError_apply (v : E k) (C : ℝ) (w : α → ℝ) :
    normalError T y v C w = T (fun x ↦ ⟪v, y x⟫_ℝ * w x) - C * T w := rfl

/-- Centering changes the affine constant by the signed distance. -/
theorem recurrence_eq (q v : E k) (d : ℝ) (l : ℕ) :
    R * T (directionalWeight g y φ q v (l + 1)) + d * T (directionalWeight g y φ q v l) =
      normalError T y v (⟪v, q⟫_ℝ - d) (directionalWeight g y φ q v l) := by
  have hid : R • directionalWeight g y φ q v (l + 1) + d • directionalWeight g y φ q v l =
      (fun x ↦ ⟪v, y x⟫_ℝ * directionalWeight g y φ q v l x) -
        (⟪v, q⟫_ℝ - d) • directionalWeight g y φ q v l := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, directionalWeight,
      inner_sub_right, pow_succ]
    field_simp [g.radius_pos.ne']
    ring
  simpa only [map_add, map_sub, map_smul, smul_eq_mul, normalError_apply] using congrArg T hid

variable (u : Fin (h + 1) → α → ℝ) (s : Fin h → Fin k)

/-- Pointwise hypothesis on larger minors for the finite family of test weights. -/
def SmallExtensions (D : ℕ) (δ : ℝ) : Prop :=
  ∀ q ∈ g.centers, ∀ l ≤ D, ∀ γ : Fin l → Fin k, ∀ j ∉ range s,
    |(extension (momentRows T y u) s (momentRow T y (weight g y φ q γ)) j).det| ≤ δ

/-- At degree l the ordered expansion costs at most k^l copies of the minor error. -/
theorem recurrence_bound (hL : 0 < L) (hminor : L ≤ |(minor (momentRows T y u) s).det|)
    (hδ : 0 ≤ δ) {q v : E k} {d : ℝ}
    (hext : ∀ γ : Fin l → Fin k, ∀ j ∉ range s,
      |(extension (momentRows T y u) s (momentRow T y (weight g y φ q γ)) j).det| ≤ δ)
    (hv : ‖v‖ = 1) (hC : ∀ z ∈ positions (momentRows T y u), ⟪v, z⟫_ℝ = ⟪v, q⟫_ℝ - d) :
    |R * T (directionalWeight g y φ q v (l + 1)) + d * T (directionalWeight g y φ q v l)| ≤
      (k : ℝ) ^ l * (k * δ / L) := by
  rw [recurrence_eq]
  refine (abs_directional_le g (normalError T y v (⟪v, q⟫_ℝ - d)) y φ q hv.le l).trans ?_
  calc
    _ ≤ ∑ _ : Fin l → Fin k, (k : ℝ) * δ / L := by
      refine Finset.sum_le_sum fun γ _ ↦ ?_
      rw [normalError_apply]
      exact moment_normal_bound T y u (weight g y φ q γ) s hL hminor hδ (hext γ) hv hC
    _ = _ := by simp

private theorem uniform_error (hL : 0 < L) (hδ : 0 ≤ δ) (hl : l < D) :
    (k : ℝ) ^ l * (k * δ / L) ≤ (k : ℝ) ^ D * δ / L := by
  have hpow : (k : ℝ) ^ (l + 1) ≤ (k : ℝ) ^ D := by
    by_cases hk : k = 0
    · simp [hk, Nat.ne_of_gt (Nat.zero_lt_of_lt hl)]
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk) hl
  rw [← mul_div_assoc, ← mul_assoc, ← pow_succ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hδ) hL.le

/-! ### Backward iteration and the weight count -/

/-- Backward bound for any available grid cardinality constant. The recurrence
is needed only at far centers, so on the plane the zero normal causes no loss. -/
theorem backward_bound_of_card (hL : 0 < L)
    (hminor : L ≤ |(minor (momentRows T y u) s).det|) (hδ : 0 ≤ δ)
    (hext : SmallExtensions g T y φ u s D δ) (hsupp : Function.support φ ⊆ y ⁻¹' A)
    (hcard : (g.centers.card : ℝ) ≤ K * R ^ (-(k : ℝ))) :
    |T φ| ≤ (∑ q ∈ g.centers, momentWeight D R (infDist q (positions (momentRows T y u))) *
      momentSum g T y φ D q) + K * D * ((k : ℝ) ^ D * δ / L) * R ^ (-(k : ℝ) - 1) := by
  let P := positions (momentRows T y u)
  have : Nonempty P :=
    (positions_nonempty (momentRows T y u) s (abs_pos.mp (hL.trans_le hminor))).to_subtype
  rw [← sum_zero g T y φ (outward P) hsupp]
  refine moment_backward_sum (d := fun q ↦ infDist q P) (U := momentSum g T y φ D)
    (a := fun q ↦ fun l ↦ T (directionalWeight g y φ q (outward P q) l))
    (e := (k : ℝ) ^ D * δ / L) (D := D) g.radius_pos (by positivity) hcard ?_ ?_ ?_
  · intro q _ _
    exact abs_directional_le_momentSum g T y φ q (norm_outward_le P q) (Nat.zero_le D)
  · intro q _ _
    exact abs_directional_le_momentSum g T y φ q (norm_outward_le P q) le_rfl
  · intro q hq hd l hl
    obtain ⟨hv, _, hC⟩ := outward_spec P q (g.radius_pos.trans hd)
    exact (recurrence_bound g T y φ u s hL hminor hδ (hext q hq l hl.le) hv hC).trans
      (uniform_error hL hδ hl)

/-- The concrete estimate using the cardinality bound of the separated grid. -/
theorem backward_bound (hL : 0 < L) (hminor : L ≤ |(minor (momentRows T y u) s).det|)
    (hδ : 0 ≤ δ) (hext : SmallExtensions g T y φ u s D δ)
    (hsupp : Function.support φ ⊆ y ⁻¹' A) :
    |T φ| ≤ (∑ q ∈ g.centers, momentWeight D R (infDist q (positions (momentRows T y u))) *
      momentSum g T y φ D q) +
        (3 * B) ^ k * D * ((k : ℝ) ^ D * δ / L) * R ^ (-(k : ℝ) - 1) :=
  backward_bound_of_card g T y φ u s hL hminor hδ hext hsupp g.card_le

/-- The very same weights satisfy the h-dimensional budget for D greater than k. -/
theorem weight_count (hL : 0 < L) (hminor : L ≤ |(minor (momentRows T y u) s).det|)
    (hR1 : R ≤ 1) (hB : 1 ≤ B) (hD : k < D) :
    ∑ q ∈ g.centers, momentWeight D R (infDist q (positions (momentRows T y u))) ≤
      21 ^ k * B ^ h * R ^ (-(h : ℝ)) * momentGeom ((D : ℝ) - k) := by
  have hdet := abs_pos.mp (hL.trans_le hminor)
  have : Nonempty (positions (momentRows T y u)) :=
    (positions_nonempty (momentRows T y u) s hdet).to_subtype
  exact g.weight_count _ (finrank_direction (momentRows T y u) s hdet) hR1 hB hD

end NormalMoments

end NullSections
