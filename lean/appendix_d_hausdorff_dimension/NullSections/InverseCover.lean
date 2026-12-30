-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MinorCount

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.MinorCount.Retained

/-! ### Solving the first-order expansions on a fixed minor

The rows of the linearization are indexed by the functions, and its columns
by all ambient coordinates. The selected square matrix is a submatrix of
these very rows. Only the Taylor approximation at pairs in the sample set
is needed, with no extension to a neighborhood.

For `D : L.Expansion σ S C ε α`, use `D.preliminary` before absorption,
`D.local_inverse` for nearby points and `D.inverseOn hS` on bounded support.
`card_pieces_le` counts the labels. The resulting `D.rank_cover` and
`D.shear_cover_uniform` separate the fixed power of C from the scale powers.
-/

variable {k m h : ℕ} (L : Retained k m h)

/-- The columns deleted by the retained projection, before choosing their order. -/
abbrev Selected := {ij // ij ∉ L.entries} ⊕ {i // i ∉ L.rows}

/-- Each ambient coordinate occurs once in the two blocks. -/
def splitCoord : L.Index ⊕ L.Selected ≃ Coord k m :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumCompl (· ∈ L.entries)) (Equiv.sumCompl (· ∈ L.rows)))

theorem card_selected : Fintype.card L.Selected = h + 1 := by
  have hc := Fintype.card_congr L.splitCoord
  simp only [Index, Coord, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_fin] at hc ⊢
  have he := L.entry_count
  have hr := L.row_count
  omega

/-- A default ordering of the selected variables. Any ordering works below. -/
def selectedOrder : Fin (h + 1) ≃ L.Selected :=
  (Fintype.equivFinOfCardEq L.card_selected).symm

theorem coord_kept (x : Point k m) (i : L.Index) :
    coord x (L.splitCoord (.inl i)) = L.project x i := by
  cases i <;> rfl

variable (σ : Fin (h + 1) ≃ L.Selected)

/-- The minor with the deleted columns in order σ. -/
def minor (G : Matrix (Fin (h + 1)) (Coord k m) ℝ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  G.submatrix id (fun i ↦ L.splitCoord (.inr (σ i)))

def selected (x : Point k m) (i : Fin (h + 1)) : ℝ :=
  coord x (L.splitCoord (.inr (σ i)))

section Delete

variable (i : Fin m) (cols : Finset (Fin k)) (e : Fin cols.card ≃ ↥cols)

/-- For the manuscript's row deletion, take the output coordinate first,
then the matrix entries in the specified column order. This includes h = 0. -/
def deleteOrder : Fin (cols.card + 1) ≃ (delete i cols).Selected := by
  let u : (delete i cols).Selected := .inr ⟨i, by simp [delete]⟩
  let v : Fin cols.card → (delete i cols).Selected := fun j ↦
    .inl ⟨(i, (e j).val), by
      intro hj
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨_, (e j).prop, rfl⟩)⟩
  refine Equiv.ofBijective (Fin.cons u v : Fin (cols.card + 1) → (delete i cols).Selected)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · apply Fin.cons_injective_of_injective
    · rintro ⟨j, hj⟩
      simp [u, v] at hj
    · intro a b hab
      exact e.injective (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inl.inj hab))))
  · rw [Fintype.card_fin, card_selected]

variable (G : Matrix (Fin (cols.card + 1)) (Coord k m) ℝ) (r : Fin (cols.card + 1))

@[simp] theorem minor_delete_zero :
    (delete i cols).minor (deleteOrder i cols e) G r 0 = G r (.inr i) := by
  rfl

@[simp] theorem minor_delete_succ (j : Fin cols.card) :
    (delete i cols).minor (deleteOrder i cols e) G r j.succ = G r (.inl (i, (e j).val)) := by
  rfl

end Delete

theorem split_row (G : Matrix (Fin (h + 1)) (Coord k m) ℝ)
    (x y : Point k m) (r : Fin (h + 1)) :
    (G.mulVec (coord y - coord x)) r =
      (∑ i : L.Index, G r (L.splitCoord (.inl i)) * (L.project y i - L.project x i)) +
      ((L.minor σ G).mulVec (L.selected σ y - L.selected σ x)) r := by
  unfold Matrix.mulVec dotProduct
  rw [← L.splitCoord.sum_comp, Fintype.sum_sum_type, ← σ.sum_comp]
  simp only [Pi.sub_apply, coord_kept, minor, Matrix.submatrix_apply, id_eq, selected]

/-- Data on the sample set for the inverse estimate. The expansion is only
required up to distance one, and all coefficient bounds are entrywise. -/
structure Expansion (S : Set (Point k m)) (C ε α : ℝ) where
  f : Point k m → Fin (h + 1) → ℝ
  G : Point k m → Matrix (Fin (h + 1)) (Coord k m) ℝ
  one_le : 1 ≤ C
  pos : 0 < α
  small : ∀ x ∈ S, ∀ r, |f x r| ≤ ε
  coeff : ∀ x ∈ S, ∀ r i, |G x r i| ≤ C
  nonsing : ∀ x ∈ S, (L.minor σ (G x)).det ≠ 0
  inv_le : ∀ x ∈ S, ∀ i j, |(L.minor σ (G x))⁻¹ i j| ≤ C
  taylor : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ r,
    |f y r - f x r - ((G x).mulVec (coord y - coord x)) r| ≤ C * dist x y ^ (1 + α)

/-- Dimension factor in the inverse constant. -/
def dimFactor : ℝ :=
  (Real.sqrt m + 1) * (1 + (h + 1 : ℝ) * (Fintype.card L.Index + 3 : ℝ))

def loss (C : ℝ) : ℝ := L.dimFactor * C ^ 2

theorem one_le_dimFactor : 1 ≤ L.dimFactor := by
  unfold dimFactor
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem one_le_loss {C : ℝ} (hC : 1 ≤ C) : 1 ≤ L.loss C :=
  one_le_mul_of_one_le_of_one_le L.one_le_dimFactor (one_le_pow₀ hC)

private lemma row_bound {ι : Type} [Fintype ι] {a b : ι → ℝ} {C e : ℝ}
    (ha : ∀ i, |a i| ≤ C) (hb : ∀ i, |b i| ≤ e) (hC : 0 ≤ C) :
    |∑ i, a i * b i| ≤ Fintype.card ι * (C * e) := by
  calc
    _ ≤ ∑ _i : ι, C * e := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hC
    _ = _ := by simp

/-- Apply the actual inverse matrix to recover every selected coordinate. -/
private lemma solve_rows {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} {C e : ℝ}
    (hA : A.det ≠ 0) (hB : ∀ i j, |A⁻¹ i j| ≤ C) (hC : 0 ≤ C)
    (hv : ∀ i, |(A.mulVec v) i| ≤ e) (j : Fin n) :
    |v j| ≤ n * (C * e) := by
  have h := row_bound (hB j) hv hC
  change |(A⁻¹.mulVec (A.mulVec v)) j| ≤ _ at h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec, Fintype.card_fin] at h

variable {L σ} {S : Set (Point k m)} {C ε α : ℝ} {x y : Point k m}

namespace Expansion

private lemma kept_bound {e : ℝ} (h : dist (L.project x) (L.project y) ≤ e)
    (i : L.Index) : |L.project y i - L.project x i| ≤ e := by
  rw [← Real.dist_eq, dist_comm]
  exact (dist_le_pi_dist _ _ i).trans h

/-- Move the retained sum to the right hand side of each Taylor equation. -/
private lemma selected_rows (D : L.Expansion σ S C ε α)
    (hx : x ∈ S) (hy : y ∈ S) (hd : dist x y ≤ 1) {e : ℝ}
    (hp : dist (L.project x) (L.project y) ≤ e) (he : ε ≤ e)
    (hr : dist x y ^ (1 + α) ≤ e) (r : Fin (h + 1)) :
    |((L.minor σ (D.G x)).mulVec (L.selected σ y - L.selected σ x)) r| ≤
      (Fintype.card L.Index + 3 : ℝ) * (C * e) := by
  have hC : 0 ≤ C := zero_le_one.trans D.one_le
  have heC : ε ≤ C * e :=
    he.trans (le_mul_of_one_le_left (dist_nonneg.trans hp) D.one_le)
  have hrow := D.taylor x hx y hy hd r
  rw [split_row L σ] at hrow
  have hrem := hrow.trans (mul_le_mul_of_nonneg_left hr hC)
  have hkeep := row_bound (fun i ↦ D.coeff x hx r (L.splitCoord (.inl i))) (kept_bound hp) hC
  have hfx := (D.small x hx r).trans heC
  have hfy := (D.small y hy r).trans heC
  rw [abs_le] at hrem hkeep hfx hfy ⊢
  constructor <;> linarith only [hrem, hkeep, hfx, hfy]

/-- The full pre-absorption estimate. Its constant is quadratic in the
common bound for the coefficients, Taylor remainder and inverse matrix. -/
theorem preliminary (D : L.Expansion σ S C ε α) (hx : x ∈ S) (hy : y ∈ S)
    (hd : dist x y ≤ 1) :
    dist x y ≤ L.loss C *
      (dist (L.project x) (L.project y) + ε + dist x y ^ (1 + α)) := by
  let e := dist (L.project x) (L.project y) + ε + dist x y ^ (1 + α)
  have hε := (abs_nonneg _).trans (D.small x hx 0)
  have hp : dist (L.project x) (L.project y) ≤ e := by
    unfold e
    exact (le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right (by positivity))
  have he : ε ≤ e := by
    unfold e
    exact (le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_right (by positivity))
  have hr : dist x y ^ (1 + α) ≤ e := le_add_of_nonneg_left (by positivity)
  have he0 : 0 ≤ e := dist_nonneg.trans hp
  have hC : 0 ≤ C := zero_le_one.trans D.one_le
  let b := ((h + 1 : ℕ) : ℝ) * (C * ((Fintype.card L.Index + 3 : ℝ) * (C * e)))
  have hb : 0 ≤ b := by unfold b; positivity
  have hs := solve_rows (D.nonsing x hx) (D.inv_le x hx) hC
    (D.selected_rows hx hy hd hp he hr)
  calc
    dist x y = dist y x := dist_comm _ _
    _ ≤ (Real.sqrt m + 1) * (C ^ 2 * e + b) := by
      apply dist_le_of_coord (by positivity)
      intro i
      obtain ⟨j, rfl⟩ := L.splitCoord.surjective i
      cases j with
      | inl j =>
        rw [coord_kept, coord_kept]
        exact (kept_bound hp j).trans
          ((le_mul_of_one_le_left he0 (one_le_pow₀ D.one_le)).trans (le_add_of_nonneg_right hb))
      | inr j =>
        obtain ⟨a, rfl⟩ := σ.surjective j
        exact (hs a).trans (le_add_of_nonneg_left (by positivity))
    _ = L.loss C * e := by
      unfold loss dimFactor b
      push_cast
      ring

end Expansion

/-! ### Absorption and a finite partition -/

/-- At distance at most this radius, the remainder in the preliminary
estimate costs at most half the distance. -/
def radius (L : Retained k m h) (C α : ℝ) : ℝ :=
  ((2 * L.loss C) ^ α⁻¹)⁻¹

theorem radius_le_one (L : Retained k m h) (hC : 1 ≤ C) (hα : 0 < α) :
    L.radius C α ≤ 1 := by
  have h : 1 ≤ 2 * L.loss C := by linarith [L.one_le_loss hC]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow h (by positivity))

/-- The local inverse inequality from the expansion, valid on any pair
within the absorption radius. -/
theorem Expansion.local_inverse (D : L.Expansion σ S C ε α)
    (hx : x ∈ S) (hy : y ∈ S) (hd : dist x y ≤ L.radius C α) :
    dist x y ≤ 2 * L.loss C * (dist (L.project x) (L.project y) + ε) := by
  have hα := D.pos
  have hM : 0 < 2 * L.loss C := by linarith [L.one_le_loss D.one_le]
  have hp : dist x y ^ α ≤ (2 * L.loss C)⁻¹ := by
    refine (Real.rpow_le_rpow dist_nonneg hd hα.le).trans_eq ?_
    unfold radius
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hM.le, inv_mul_cancel₀ hα.ne',
      Real.rpow_one]
  have hhalf : (2 * L.loss C) * dist x y ^ α ≤ 1 :=
    (mul_le_mul_of_nonneg_left hp hM.le).trans_eq (mul_inv_cancel₀ hM.ne')
  have hrem := mul_le_mul_of_nonneg_right hhalf (dist_nonneg (x := x) (y := y))
  have hpre := D.preliminary hx hy (hd.trans (L.radius_le_one D.one_le hα))
  rw [Real.rpow_add_of_nonneg dist_nonneg zero_le_one hα.le, Real.rpow_one] at hpre
  linarith only [hpre, hrem]

/-- A grid of mesh 1/q in each ambient coordinate of the support box. -/
abbrev Grid (k m : ℕ) (B q : ℝ) :=
  Coord k m → Fin (⌊2 * B * q⌋₊ + 1)

/-- Clip at the top to define a total map, also outside the support. -/
def grid (B q : ℝ) (x : Point k m) : Grid k m B q :=
  fun i ↦ ⟨min ⌊(coord x i - coord 0 i + B) * q⌋₊ ⌊2 * B * q⌋₊,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {B q : ℝ}

private lemma grid_bounds (hx : x ∈ Metric.closedBall (0 : Point k m) B)
    (hq : 0 < q) (i : Coord k m) :
    ((grid B q x i).val : ℝ) ≤ (coord x i - coord 0 i + B) * q ∧
      (coord x i - coord 0 i + B) * q < ((grid B q x i).val : ℝ) + 1 := by
  have hh := abs_le.mp ((coord_le_dist x 0 i).trans (Metric.mem_closedBall.mp hx))
  have h₀ : 0 ≤ (coord x i - coord 0 i + B) * q :=
    mul_nonneg (by linarith) hq.le
  have h₁ : (coord x i - coord 0 i + B) * q ≤ 2 * B * q :=
    mul_le_mul_of_nonneg_right (by linarith) hq.le
  simp only [grid, min_eq_left (Nat.floor_mono h₁)]
  exact ⟨Nat.floor_le h₀, Nat.lt_floor_add_one _⟩

theorem grid_dist (hx : x ∈ Metric.closedBall (0 : Point k m) B)
    (hy : y ∈ Metric.closedBall (0 : Point k m) B)
    (hq : 0 < q) (hxy : grid B q x = grid B q y) :
    dist x y ≤ (Real.sqrt m + 1) * q⁻¹ := by
  apply dist_le_of_coord (by positivity)
  intro i
  have h₁ := grid_bounds hx hq i
  have h₂ := grid_bounds hy hq i
  rw [hxy] at h₁
  rw [← one_div, le_div_iff₀ hq, ← abs_of_pos hq, ← abs_mul, abs_le]
  constructor <;> linarith

/-- Reciprocal mesh adjusted for the Euclidean output factor of the metric. -/
def frequency (L : Retained k m h) (C α : ℝ) : ℝ :=
  (Real.sqrt m + 1) * (2 * L.loss C) ^ α⁻¹

theorem frequency_pos (L : Retained k m h) (hC : 1 ≤ C) (α : ℝ) :
    0 < L.frequency C α := by
  have hm := zero_lt_one.trans_le (L.one_le_loss hC)
  unfold frequency
  positivity

theorem piece_diameter (L : Retained k m h) (hC : 1 ≤ C)
    (hx : x ∈ Metric.closedBall (0 : Point k m) B)
    (hy : y ∈ Metric.closedBall (0 : Point k m) B)
    (hxy : grid B (L.frequency C α) x = grid B (L.frequency C α) y) :
    dist x y ≤ L.radius C α := by
  refine (grid_dist hx hy (L.frequency_pos hC α) hxy).trans_eq ?_
  unfold frequency radius
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The partition and constant required by the rank and shear estimates. -/
theorem Expansion.inverseOn (D : L.Expansion σ S C ε α)
    (hS : S ⊆ Metric.closedBall 0 B) :
    L.InverseOn (grid B (L.frequency C α)) S (2 * L.loss C) ε :=
  fun _ hx _ hy he ↦ D.local_inverse hx hy (L.piece_diameter D.one_le (hS hx) (hS hy) he)

/-! ### Counting with fixed powers of the common bound -/

theorem card_grid_le (k m : ℕ) (hB : 0 ≤ B) (hq : 0 ≤ q) :
    (Fintype.card (Grid k m B q) : ℝ) ≤ (2 * B * q + 1) ^ (m * k + m) := by
  simp only [Grid, Fintype.card_fun, Fintype.card_fin, Coord, Fintype.card_sum,
    Fintype.card_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.floor_le (by positivity)) _) _

/-- The dependence on C separates from all support and dimension factors. -/
theorem frequency_eq (L : Retained k m h) (hC : 1 ≤ C) (α : ℝ) :
    L.frequency C α = L.frequency 1 α * C ^ (2 * α⁻¹) := by
  have hD := zero_le_one.trans L.one_le_dimFactor
  have hC₀ := zero_le_one.trans hC
  unfold frequency loss
  rw [one_pow, mul_one, ← mul_assoc 2 L.dimFactor, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_mul hC₀, Real.rpow_two, mul_assoc]

/-- Independent of C. The same bound applies even when the support is empty. -/
def gridCost (L : Retained k m h) (B α : ℝ) : ℝ :=
  (2 * B * L.frequency 1 α + 1) ^ (m * k + m)

def gridDegree (k m : ℕ) (α : ℝ) : ℕ :=
  ⌈2 * α⁻¹ * ((m * k + m : ℕ) : ℝ)⌉₊

/-- At most a constant times C to the ceiling of 2(mk+m)/α pieces. -/
theorem card_pieces_le (L : Retained k m h) (hC : 1 ≤ C) (hB : 0 ≤ B) (hα : 0 < α) :
    (Fintype.card (Grid k m B (L.frequency C α)) : ℝ) ≤
      L.gridCost B α * C ^ gridDegree k m α := by
  have hq := L.frequency_pos hC α
  have hq₁ := L.frequency_pos (C := 1) le_rfl α
  have hC₀ := zero_le_one.trans hC
  have hs : 1 ≤ C ^ (2 * α⁻¹) := Real.one_le_rpow hC (by positivity)
  have hw : 2 * B * L.frequency C α + 1 ≤
      (2 * B * L.frequency 1 α + 1) * C ^ (2 * α⁻¹) := by
    rw [L.frequency_eq hC α, ← mul_assoc, add_mul, one_mul]
    exact add_le_add le_rfl hs
  refine (card_grid_le k m hB hq.le).trans ((pow_le_pow_left₀ (by positivity) hw _).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast hC₀]
  unfold gridCost gridDegree
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hC (Nat.le_ceil _)

/-- Refining the enlarged inverse images back to the counting scale costs
at most a further 2(mk+m) powers of C. -/
theorem refineCost_le (L : Retained k m h) (hC : 1 ≤ C) {a : ℝ} (ha : 0 ≤ a) :
    refineCost k m (2 * L.loss C * a) ≤
      refineCost k m (2 * L.dimFactor * a) * C ^ (2 * (m * k + m)) := by
  have hD := zero_le_one.trans L.one_le_dimFactor
  unfold refineCost loss
  rw [pow_mul C, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add (by apply le_of_eq; ring) (one_le_pow₀ hC)

/-- Constant for a retained grid of cost w and a refinement with extra
factor a. All dependence on C is separated out in the cover theorems. -/
def coverCost (L : Retained k m h) (B α w a : ℝ) : ℝ :=
  L.gridCost B α * w * refineCost k m (2 * L.dimFactor * a)

def coverDegree (k m : ℕ) (α : ℝ) : ℕ :=
  gridDegree k m α + 2 * (m * k + m)

theorem coverCost_nonneg (L : Retained k m h) (hB : 0 ≤ B) (α : ℝ)
    {w a : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) : 0 ≤ L.coverCost B α w a := by
  have hD := zero_le_one.trans L.one_le_dimFactor
  have hq := L.frequency_pos (C := 1) le_rfl α
  unfold coverCost gridCost refineCost
  positivity

private lemma cover_bound (L : Retained k m h) (hC : 1 ≤ C) (hB : 0 ≤ B) (hα : 0 < α)
    {w a : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) :
    (Fintype.card (Grid k m B (L.frequency C α)) : ℝ) * w *
        refineCost k m (2 * L.loss C * a) ≤
      L.coverCost B α w a * C ^ coverDegree k m α := by
  have hL := zero_le_one.trans (L.one_le_loss hC)
  have hg := L.card_pieces_le hC hB hα
  have hf := L.refineCost_le hC ha
  have hn : 0 ≤ refineCost k m (2 * L.loss C * a) := by unfold refineCost; positivity
  have hp := (Nat.cast_nonneg _).trans hg
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hg hw) hf hn (mul_nonneg hp hw)).trans_eq ?_
  unfold coverCost coverDegree
  rw [pow_add]
  ring

namespace Expansion

variable {R t H Y : ℝ}

/-- Rank cover with a fixed polynomial loss. This is the input to
`ScaleBound.rank_le` and `ScaleBound.spatial_le`. -/
theorem rank_cover (D : L.Expansion σ S C ε α) (hB : 0 ≤ B) (hS : S ⊆ Metric.closedBall 0 B)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hε : ε ≤ R) :
    BallCover S R
      ((L.coverCost B α ((2 * B + 1) ^ Fintype.card L.Index) 2 * C ^ coverDegree k m α) *
        R ^ (-((m : ℝ) * k + m - h - 1))) := by
  have hL := zero_le_one.trans (L.one_le_loss D.one_le)
  apply ((D.inverseOn hS).rank_cover (by positivity) hB hS hR hR₁ hε).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm 2 (2 * L.loss C)]
  exact L.cover_bound D.one_le hB D.pos (by positivity) (by positivity)

/-- One polynomial loss for all shears with bounded horizontal center,
suitable for `ScaleBound.shear_density_le` and `ScaleBound.shear_sum_sq_le`. -/
theorem shear_cover_uniform (D : L.Expansion σ S C ε α)
    (hB : 0 ≤ B) (hS : S ⊆ Metric.closedBall 0 B)
    (hε : ε ≤ t) (ht : 0 < t) (htH : t ≤ H) {y : E k} (hy : ‖y‖ ≤ Y) (a : Point k m) :
    BallCover (S ∩ shearBox y a H t) t
      ((L.coverCost B α (3 ^ L.entries.card) (3 + k * Y) * C ^ coverDegree k m α) *
        (H / t) ^ ((m : ℝ) * k - h)) := by
  have hL := zero_le_one.trans (L.one_le_loss D.one_le)
  have hY := (norm_nonneg _).trans hy
  have hH := ht.trans_le htH
  apply ((D.inverseOn hS).shear_cover_uniform (by positivity) hε ht htH hy a).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact L.cover_bound D.one_le hB D.pos (by positivity) (by positivity)

end Expansion

end NullSections.MinorCount.Retained
