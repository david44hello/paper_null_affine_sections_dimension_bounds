-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.BandTaylor

/-! ### First-order expansion of a dyadic series on a good set

The two centers need only satisfy the
band bounds individually. The segment estimate is used only at the coarser scales.
-/

variable {α K r : ℝ}

private lemma side_pow (n : ℕ) : side n = (2⁻¹ : ℝ) ^ n := by
  rw [side, zpow_neg, zpow_natCast, inv_pow]

private lemma side_pos (n : ℕ) : 0 < side n := by
  rw [side_pow]
  positivity

private lemma side_add (i j : ℕ) : side (i + j) = side i * side j := by
  simp only [side_pow, pow_add]

/-- Sum of the geometric progression with ratio `(1/2)^α` for positive α. -/
def geom (α : ℝ) : ℝ := (1 - (2⁻¹ : ℝ) ^ α)⁻¹

theorem geom_pos (hα : 0 < α) : 0 < geom α :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα))

private lemma geom_sum (hα : 0 < α) :
    HasSum (fun n : ℕ ↦ side n ^ α) (geom α) := by
  have h := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (2⁻¹ : ℝ) ^ α)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  refine h.congr_fun fun n ↦ ?_
  rw [side_pow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]

/-- One geometric series for the coarse bands and three for the fine bands
(the two function values and the linear term). -/
def constant (α : ℝ) : ℝ := geom (1 - α) + 3 * geom α

theorem geom_le_constant (hα : 0 < α) (hα₁ : α < 1) : geom α ≤ constant α := by
  unfold constant
  linarith [geom_pos hα, geom_pos (sub_pos.mpr hα₁)]

theorem constant_pos (hα : 0 < α) (hα₁ : α < 1) : 0 < constant α :=
  (geom_pos hα).trans_le (geom_le_constant hα hα₁)

private lemma coarse_weight {s t : ℝ} (hα : α < 1) (hK : 0 ≤ K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (h : r ≤ s * t) :
    K * r ^ 2 * t ^ (α - 1) ≤ K * r ^ (1 + α) * s ^ (1 - α) := by
  have hpow : r ^ (2 : ℕ) = r ^ (1 + α) * r ^ (1 - α) := by
    rw [← Real.rpow_add hr, show 1 + α + (1 - α) = (2 : ℝ) by ring]
    norm_num
  rw [hpow, ← mul_assoc, mul_assoc (K * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (s * t) ^ (1 - α) * t ^ (α - 1) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr.le h (sub_nonneg.mpr hα.le)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hs.le ht.le, mul_assoc, ← Real.rpow_add ht,
        show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, mul_one]

private lemma fine_weight {s t : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (h : t ≤ s * r) :
    3 * K * r * t ^ α ≤ 3 * K * r ^ (1 + α) * s ^ α := by
  calc
    _ ≤ 3 * K * r * (s * r) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le h hα.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hs.le hr.le, Real.rpow_add hr, Real.rpow_one]
      ring

/-- Sum the errors at an arbitrary distance in [0,1]. The finite coarse sum
is read backwards from the last side at least r. The remaining infinite tail
is read forwards from the first side below r. -/
theorem sum_remainder_le {e : ℕ → ℝ} {E : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hK : 0 ≤ K) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (he : HasSum e E)
    (hc : ∀ n, r ≤ side n → |e n| ≤ K * r ^ 2 * side n ^ (α - 1))
    (hf : ∀ n, side n < r → |e n| ≤ 3 * K * r * side n ^ α) :
    |E| ≤ constant α * K * r ^ (1 + α) := by
  rcases hr.eq_or_lt with hzero | hr
  · subst r
    have hz : e = fun _ ↦ 0 := by
      funext n
      simpa using hc n (side_pos n).le
    rw [hz] at he
    rw [he.unique hasSum_zero, abs_zero, Real.zero_rpow (by positivity : (1 + α) ≠ 0), mul_zero]
  obtain ⟨N, hbelow, habove⟩ := exists_nat_pow_near_of_lt_one hr hr₁
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  rw [← side_pow] at hbelow habove
  have hone (j : ℕ) : side j ≤ 1 := by
    rw [side_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hhead : |∑ n ∈ Finset.range (N + 1), e n| ≤
      K * r ^ (1 + α) * geom (1 - α) := by
    rw [← Finset.sum_range_reflect e (N + 1), Nat.add_sub_cancel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
      (sum_le_hasSum _ (fun j _ ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (side_pos j).le _))
        ((geom_sum (sub_pos.mpr hα₁)).mul_left (K * r ^ (1 + α)))))
    intro j hj
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h : r ≤ side j * side (N - j) := by
      rw [← side_add, Nat.add_sub_of_le hjN]
      exact habove
    exact (hc _ (h.trans (mul_le_of_le_one_left (side_pos _).le (hone j)))).trans
      (coarse_weight hα₁ hK hr (side_pos _) (side_pos _) h)
  have htail : |E - ∑ n ∈ Finset.range (N + 1), e n| ≤
      3 * K * r ^ (1 + α) * geom α := by
    rw [← Real.norm_eq_abs]
    refine ((hasSum_nat_add_iff' (N + 1)).mpr he).norm_le_of_bounded
      ((geom_sum hα).mul_left (3 * K * r ^ (1 + α))) fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have h : side (j + (N + 1)) ≤ side j * r := by
      rw [side_add]
      exact mul_le_mul_of_nonneg_left hbelow.le (side_pos j).le
    have hlt : side (j + (N + 1)) < r := by
      rw [side_add]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (side_pos _).le (hone j)) hbelow
    exact (hf _ hlt).trans (fine_weight hα hK hr (side_pos _) (side_pos _) h)
  calc
    _ ≤ |E - ∑ n ∈ Finset.range (N + 1), e n| + |∑ n ∈ Finset.range (N + 1), e n| := by
      simpa only [sub_add_cancel] using
        abs_add_le (E - ∑ n ∈ Finset.range (N + 1), e n) (∑ n ∈ Finset.range (N + 1), e n)
    _ ≤ _ := (add_le_add htail hhead).trans_eq (by unfold constant; ring)

section Centers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p q : X} {f : ℕ → X → ℝ} {g : ℕ → X → (X →L[ℝ] ℝ)}
    {F : X → ℝ} {G : X → (X →L[ℝ] ℝ)}

/-- Pointwise data at a good center. The two series are required only there. -/
structure Center (f : ℕ → X → ℝ) (g : ℕ → X → (X →L[ℝ] ℝ))
    (F : X → ℝ) (G : X → (X →L[ℝ] ℝ)) (K α : ℝ) (p : X) : Prop where
  value_sum : HasSum (fun n ↦ f n p) (F p)
  gradient_sum : HasSum (fun n ↦ g n p) (G p)
  value : ∀ n, |f n p| ≤ K * side n ^ (1 + α)
  gradient : ∀ n, ‖g n p‖ ≤ K * side n ^ α

theorem Center.nonneg (hp : Center f g F G K α p) : 0 ≤ K := by
  simpa [side] using (norm_nonneg _).trans (hp.gradient 0)

/-- The gradient series alone costs just one geometric factor. -/
theorem gradient_le (hα : 0 < α) (hs : HasSum (fun n ↦ g n p) (G p))
    (hg : ∀ n, ‖g n p‖ ≤ K * side n ^ α) : ‖G p‖ ≤ geom α * K := by
  rw [mul_comm]
  exact hs.norm_le_of_bounded ((geom_sum hα).mul_left K) hg

theorem Center.gradient_le (hp : Center f g F G K α p) (hα : 0 < α) (hα₁ : α < 1) :
    ‖G p‖ ≤ constant α * K :=
  (BandTaylor.gradient_le hα hp.gradient_sum hp.gradient).trans
    (mul_le_mul_of_nonneg_right (geom_le_constant hα hα₁) hp.nonneg)

private lemma fine_remainder (hp : Center f g F G K α p) (hq : Center f g F G K α q)
    (n : ℕ) (ht : side n < dist p q) :
    |f n q - f n p - g n p (q - p)| ≤ 3 * K * dist p q * side n ^ α := by
  have hk := hp.nonneg
  have hn := side_pos n
  have hv : K * side n ^ (1 + α) ≤ K * dist p q * side n ^ α := by
    rw [Real.rpow_add hn, Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hk) (by positivity)
  have hg : |g n p (q - p)| ≤ K * dist p q * side n ^ α := by
    rw [← Real.norm_eq_abs, mul_right_comm]
    refine ((g n p).le_opNorm _).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact mul_le_mul_of_nonneg_right (hp.gradient n) dist_nonneg
  calc
    _ ≤ (|f n q| + |f n p|) + |g n p (q - p)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add ((hq.value n).trans hv) ((hp.value n).trans hv))
      hg).trans_eq (by ring)

/-- First-order expansion between two good points at distance at most one,
including coincident points. No regularity of the sum off the good set is used. -/
theorem expansion (hα : 0 < α) (hα₁ : α < 1) (hp : Center f g F G K α p)
    (hq : Center f g F G K α q) (hr : dist p q ≤ 1)
    (hc : ∀ n, dist p q ≤ side n →
      |f n q - f n p - g n p (q - p)| ≤ K * dist p q ^ 2 * side n ^ (α - 1)) :
    |F q - F p - G p (q - p)| ≤ constant α * K * dist p q ^ (1 + α) ∧
      ‖G p‖ ≤ constant α * K := by
  have he : HasSum (fun n ↦ f n q - f n p - g n p (q - p))
      (F q - F p - G p (q - p)) :=
    (hq.value_sum.sub hp.value_sum).sub (hasSum_apply hp.gradient_sum (q - p))
  exact ⟨sum_remainder_le hα hα₁ hp.nonneg dist_nonneg hr he hc (fine_remainder hp hq),
    hp.gradient_le hα hα₁⟩

/-! ### Obtaining the coarse estimate on a single segment -/

/-- Only one-dimensional derivatives along the segment are needed. The second
derivative is taken in the direction `q - p` twice, so its bound already
includes the squared length of the segment. -/
theorem segment_remainder_le {u : X → ℝ} {L : X →L[ℝ] ℝ} {v a : ℝ → ℝ} {B : ℝ}
    (h0 : v 0 = L (q - p))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ u (p + s • (q - p))) (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (a t) (Icc 0 1) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, |a t| ≤ B) :
    |u q - u p - L (q - p)| ≤ B := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hB := (abs_nonneg _).trans (ha 0 hz)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t - v 0‖ ≤ B := by
    refine ((convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hv
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using ha s hs) hz ht).trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right hB ht.2
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun s : ℝ ↦ u (p + s • (q - p)) - s * v 0) (v t - v 0) (Icc 0 1) t := by
    simpa only [id_eq, one_mul] using!
      (hu t ht).sub ((hasDerivWithinAt_id t (Icc 0 1)).mul_const (v 0))
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le he hd hz ho
  rw [sub_right_comm, ← h0]
  simpa only [zero_smul, one_smul, add_sub_cancel, add_zero, zero_mul, one_mul, sub_zero,
    norm_one, mul_one, Real.norm_eq_abs, abs_one] using h

/-- A uniform bound on the second Fréchet derivative suffices for the segment
estimate. The hypotheses on the derivatives are local to the segment. -/
theorem segment_remainder_le_of_fderiv {u : X → ℝ} {D : X → (X →L[ℝ] ℝ)}
    {H : X → (X →L[ℝ] (X →L[ℝ] ℝ))} {M : ℝ}
    (h : ∀ x ∈ segment ℝ p q, HasFDerivAt u (D x) x ∧
      HasFDerivAt D (H x) x ∧ ‖H x‖ ≤ M) :
    |u q - u p - D p (q - p)| ≤ M * dist p q ^ 2 := by
  let z (t : ℝ) := p + t • (q - p)
  have hz (t : ℝ) : HasDerivAt z (q - p) t := by
    simpa only [z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have hzmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ segment ℝ p q := by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  refine segment_remainder_le (v := fun t ↦ D (z t) (q - p))
    (a := fun t ↦ H (z t) (q - p) (q - p)) (by simp [z]) ?_ ?_ ?_
  · intro t ht
    exact ((h _ (hzmem t ht)).1.comp_hasDerivAt t (hz t)).hasDerivWithinAt
  · intro t ht
    have hd := (h _ (hzmem t ht)).2.1.comp_hasDerivAt t (hz t)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hd.clm_apply (hasDerivAt_const t (q - p))).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    rw [← Real.norm_eq_abs, dist_comm, dist_eq_norm, sq, ← mul_assoc]
    refine ((H (z t) (q - p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    exact ((H (z t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h _ (hzmem t ht)).2.2 (norm_nonneg _))

/-- The good-set expansion with a bound on the Hessian of each coarse band. -/
theorem expansion_of_fderiv (hα : 0 < α) (hα₁ : α < 1) (hp : Center f g F G K α p)
    (hq : Center f g F G K α q) (hr : dist p q ≤ 1)
    {H : ℕ → X → (X →L[ℝ] (X →L[ℝ] ℝ))}
    (hc : ∀ n, dist p q ≤ side n → ∀ x ∈ segment ℝ p q,
      HasFDerivAt (f n) (g n x) x ∧ HasFDerivAt (g n) (H n x) x ∧
        ‖H n x‖ ≤ K * side n ^ (α - 1)) :
    |F q - F p - G p (q - p)| ≤ constant α * K * dist p q ^ (1 + α) ∧
      ‖G p‖ ≤ constant α * K := by
  refine expansion hα hα₁ hp hq hr fun n hn ↦ ?_
  rw [mul_right_comm]
  exact segment_remainder_le_of_fderiv (hc n hn)

end Centers

/-! ### Matrix rows for the inverse estimate

`Joint`, `Column` and `coordinates` unfold to the same types and function as
`MinorCount.Point`, `MinorCount.Coord` and `MinorCount.coord`, respectively.
The two conclusions of `row_bounds` have the form of the coefficient and
Taylor fields in `MinorCount.Retained.Expansion`.
-/

abbrev Joint (k m : ℕ) := Mat k m × E m
abbrev Column (k m : ℕ) := (Fin m × Fin k) ⊕ Fin m

variable {k m : ℕ} {ι : Type*}

def coordinates (x : Joint k m) : Column k m → ℝ :=
  Sum.elim (fun ij ↦ x.1 ij.1 ij.2) (fun i ↦ x.2 i)

/-- One matrix entry or one output coordinate. -/
def axis : Column k m → Joint k m :=
  Sum.elim (fun ij ↦ (Matrix.single ij.1 ij.2 1, 0))
    (fun i ↦ (0, EuclideanSpace.basisFun (Fin m) ℝ i))

theorem norm_axis_le (i : Column k m) : ‖axis i‖ ≤ 1 := by
  rw [Prod.norm_def]
  cases i with
  | inl ij =>
    refine max_le ((Matrix.norm_le_iff zero_le_one).mpr ?_) (by simp [axis])
    intro a b
    simp only [axis, Sum.elim_inl, Matrix.single_apply]
    split <;> simp
  | inr i =>
    exact max_le (by simp [axis]) ((EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one i).le

theorem sum_coordinates (x : Joint k m) :
    ∑ i, coordinates x i • axis i = x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply Prod.ext
  · simpa [coordinates, axis, Prod.fst_sum] using (Matrix.matrix_eq_sum_single x.1).symm
  · simpa [coordinates, axis, Prod.snd_sum] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x.2

/-- Matrix of the row gradients, in the ordering of the ambient coordinates. -/
def rows (D : ι → (Joint k m →L[ℝ] ℝ)) : Matrix ι (Column k m) ℝ :=
  Matrix.of fun j i ↦ D j (axis i)

theorem rows_coeff_le (D : ι → (Joint k m →L[ℝ] ℝ)) (j : ι) (i : Column k m) :
    letI : NormedAddCommGroup (Joint k m →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    |rows D j i| ≤ ‖D j‖ := by
  rw [← Real.norm_eq_abs]
  exact ((D j).le_opNorm (axis i)).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_axis_le i))

theorem rows_mulVec (D : ι → (Joint k m →L[ℝ] ℝ)) (x y : Joint k m) (j : ι) :
    ((rows D).mulVec (coordinates y - coordinates x)) j = D j (y - x) := by
  have h : coordinates y - coordinates x = coordinates (y - x) := by
    funext i
    cases i <;> rfl
  rw [h]
  calc
    _ = D j (∑ i, coordinates (y - x) i • axis i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by rw [sum_coordinates]

/-- The two uniform estimates for any family of rows. A common larger
constant C can also account for the size of the inverse minor. -/
theorem row_bounds {S : Set (Joint k m)} {C : ℝ}
    {f : ι → ℕ → Joint k m → ℝ} {g : ι → ℕ → Joint k m → (Joint k m →L[ℝ] ℝ)}
    {F : Joint k m → ι → ℝ} {G : Joint k m → ι → (Joint k m →L[ℝ] ℝ)}
    (hα : 0 < α) (hα₁ : α < 1) (hC : constant α * K ≤ C)
    (hs : ∀ x ∈ S, ∀ j, Center (f j) (g j) (fun z ↦ F z j) (fun z ↦ G z j) K α x)
    (hc : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ j n, dist x y ≤ side n →
      |f j n y - f j n x - g j n x (y - x)| ≤ K * dist x y ^ 2 * side n ^ (α - 1)) :
    (∀ x ∈ S, ∀ j i, |rows (G x) j i| ≤ C) ∧
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ j,
      |F y j - F x j - ((rows (G x)).mulVec (coordinates y - coordinates x)) j| ≤
        C * dist x y ^ (1 + α)) := by
  constructor
  · intro x hx j i
    exact (rows_coeff_le (G x) j i).trans (((hs x hx j).gradient_le hα hα₁).trans hC)
  · intro x hx y hy hr j
    rw [rows_mulVec]
    exact (expansion hα hα₁ (hs x hx j) (hs y hy j) hr (hc x hx y hy hr j)).1.trans
      (mul_le_mul_of_nonneg_right hC (by positivity))

end NullSections.BandTaylor
