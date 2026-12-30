-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Defs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.MinorCount

/-! ### Counting at the horizontal scale and in sheared boxes

The geometry is in the joint output space. All losses in the inverse estimate,
the number of pieces and the ball bounds are explicit. No lower growth exponent
for an individual output law is needed.

* For (2.10), use `ScaleBound.rank_of_cells` for a given cell cover, or pass
  `Retained.InverseOn.rank_cover` to `ScaleBound.rank_le` and `ScaleBound.spatial_le`.
* For (2.11), `ScaleBound.shear_density_of_inverse` bounds one box. Use
  `Retained.InverseOn.shear_cover_uniform` with `ScaleBound.shear_sum_sq_le`
  to transfer a finite volume estimate for box majorants.
-/

abbrev Point (k m : ℕ) := Mat k m × E m

variable {k m h : ℕ} {Q : Chart k m} {θ D t N R H C K : ℝ} {S : Set (Point k m)}

-- Specify the topology from the entrywise matrix norm for metric balls.
private local instance matrixBorel :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

/-- The two inputs at a single radius. The individual estimate need only hold
almost everywhere in the matrix parameter. -/
structure ScaleBound (Q : Chart k m) (θ D t N : ℝ) : Prop where
  pos : 0 < t
  direction_nonneg : 0 ≤ D
  output_nonneg : 0 ≤ N
  direction : BallBoundAt Q.ξ ((m : ℝ) * k - θ) D t
  output : ∀ᵐ A ∂Q.ξ, ∀ u, Q.out A (Metric.closedBall u t) ≤ ENNReal.ofReal N

/-- Disintegrate a joint closed ball. Its matrix projection and each nonempty
output section have the same radius, by the product metric. -/
theorem ScaleBound.joint_ball_le (b : ScaleBound Q θ D t N) (p : Point k m) :
    jointOutputMeasure Q.ξ Q.out (Metric.closedBall p t) ≤
      ENNReal.ofReal (D * t ^ ((m : ℝ) * k - θ) * N) := by
  have : ProbabilityTheory.IsSFiniteKernel Q.out := by unfold Chart.out; infer_instance
  rw [jointOutputMeasure_apply _ _ measurableSet_closedBall]
  calc
    _ ≤ ∫⁻ A, (Metric.closedBall p.1 t).indicator (fun _ ↦ ENNReal.ofReal N) A ∂Q.ξ := by
      apply lintegral_mono_ae
      filter_upwards [b.output] with A hA
      by_cases ha : A ∈ Metric.closedBall p.1 t
      · rw [Set.indicator_of_mem ha]
        refine (measure_mono ?_).trans (hA p.2)
        intro u hu
        exact (le_max_right _ _).trans (show max (dist A p.1) (dist u p.2) ≤ t from hu)
      · rw [Set.indicator_of_notMem ha]
        have he : Prod.mk A ⁻¹' Metric.closedBall p t = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun u hu ↦ ha ?_
          exact (le_max_left _ _).trans (show max (dist A p.1) (dist u p.2) ≤ t from hu)
        rw [he, measure_empty]
    _ = ENNReal.ofReal N * Q.ξ (Metric.closedBall p.1 t) := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    _ ≤ _ := by
      rw [mul_comm _ N, ENNReal.ofReal_mul b.output_nonneg]
      exact mul_le_mul_right (b.direction p.1) _

/-- A finite closed-ball cover, with a real upper bound on its cardinality. -/
def BallCover {X : Type*} [PseudoMetricSpace X] (T : Set X) (r M : ℝ) : Prop :=
  ∃ F : Finset X, (F.card : ℝ) ≤ M ∧ T ⊆ ⋃ x ∈ F, Metric.closedBall x r

section Covers

variable {X ι : Type*} [PseudoMetricSpace X] {T : Set X} {r M : ℝ}

theorem BallCover.mono (hc : BallCover T r M) (hMK : M ≤ K) : BallCover T r K := by
  obtain ⟨F, hF, hT⟩ := hc
  exact ⟨F, hF.trans hMK, hT⟩

/-- Choose one representative of every occupied cell. Empty cells need no points. -/
theorem BallCover.of_cells (F : Finset ι) (cell : ι → Set X) (hcard : (F.card : ℝ) ≤ M)
    (hcov : T ⊆ ⋃ i ∈ F, cell i)
    (hinv : ∀ i ∈ F, ∀ x ∈ T ∩ cell i, ∀ y ∈ T ∩ cell i, dist x y ≤ r) :
    BallCover T r M := by
  classical
  let G := F.filter fun i ↦ (T ∩ cell i).Nonempty
  have hG : ∀ i : G, (T ∩ cell i.val).Nonempty := fun i ↦ (Finset.mem_filter.mp i.prop).2
  let c : G → X := fun i ↦ (hG i).choose
  refine ⟨Finset.univ.image c, ?_, ?_⟩
  · apply le_trans _ hcard
    have hle : (Finset.univ.image c).card ≤ F.card := by
      apply Finset.card_image_le.trans
      simpa using (show G.card ≤ F.card from Finset.card_filter_le _ _)
    exact_mod_cast hle
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
    let j : G := ⟨i, Finset.mem_filter.mpr ⟨hi, x, hx, hxi⟩⟩
    exact mem_iUnion₂.mpr ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j),
      hinv i hi x ⟨hx, hxi⟩ (c j) (hG j).choose_spec⟩

/-- Refine each ball of a cover without identifying or measuring the overlaps. -/
theorem BallCover.refine (hc : BallCover T r M) (hK : 0 ≤ K)
    (hf : ∀ x : X, BallCover (Metric.closedBall x r) t K) : BallCover T t (M * K) := by
  classical
  obtain ⟨F, hF, hT⟩ := hc
  choose G hG hsub using hf
  refine ⟨F.biUnion G, ?_, ?_⟩
  · calc
      _ ≤ ((∑ x ∈ F, (G x).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ x ∈ F, ((G x).card : ℝ) := by simp
      _ ≤ ∑ _x ∈ F, K := Finset.sum_le_sum fun x _ ↦ hG x
      _ = (F.card : ℝ) * K := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hF hK
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hT hy)
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hsub x hyx)
    exact mem_iUnion₂.mpr ⟨z, Finset.mem_biUnion.mpr ⟨x, hx, hz⟩, hyz⟩

private lemma grid_dist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (he : ⌊a / t⌋₊ = ⌊b / t⌋₊) : |a - b| ≤ t := by
  have ha₁ := Nat.floor_le (div_nonneg ha ht.le)
  have hb₁ := Nat.floor_le (div_nonneg hb ht.le)
  have ha₂ := Nat.lt_floor_add_one (a / t)
  have hb₂ := Nat.lt_floor_add_one (b / t)
  rw [he] at ha₁ ha₂
  have hd : |a / t - b / t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul] at hd
  exact hd

/-- Subdivide the retained coordinates at mesh t, separately on each piece.
The inverse hypothesis is tested only on pairs in the same piece. -/
theorem BallCover.of_grid {P : Type*} [Fintype P] [Fintype ι] {B : ℝ}
    (piece : X → P) (f : X → ι → ℝ) (a : ι → ℝ) (ht : 0 < t) (hB : 0 ≤ B)
    (hbox : ∀ x ∈ T, ∀ i, |f x i - a i| ≤ B)
    (hinv : ∀ x ∈ T, ∀ y ∈ T, piece x = piece y →
      (∀ i, |f x i - f y i| ≤ t) → dist x y ≤ r) :
    BallCover T r ((Fintype.card P : ℝ) * (2 * B / t + 1) ^ Fintype.card ι) := by
  classical
  let n := ⌊2 * B / t⌋₊ + 1
  let grid := Fintype.piFinset fun _ : ι ↦ Finset.range n
  let code := fun x : X ↦ (piece x, fun i ↦ ⌊(f x i - a i + B) / t⌋₊)
  refine BallCover.of_cells ((Finset.univ : Finset P) ×ˢ grid) (fun j ↦ {x | code x = j})
    ?_ ?_ ?_
  · simp only [grid, Finset.card_product, Finset.card_univ, Fintype.card_piFinset,
      Finset.card_range, Finset.prod_const, Nat.cast_mul, Nat.cast_pow]
    have hn : (n : ℝ) ≤ 2 * B / t + 1 := by
      unfold n
      push_cast
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    gcongr
  · intro x hx
    refine mem_iUnion₂.mpr ⟨code x, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbox x hx i)).2])
      ht.le)
  · intro j _ x hx y hy
    have he : code x = code y := hx.2.trans hy.2.symm
    refine hinv x hx.1 y hy.1 (congrArg Prod.fst he) fun i ↦ ?_
    have h := grid_dist (a := f x i - a i + B) (b := f y i - a i + B)
      (by linarith [(abs_le.mp (hbox x hx.1 i)).1])
      (by linarith [(abs_le.mp (hbox y hy.1 i)).1]) ht (congrFun (congrArg Prod.snd he) i)
    simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using h

end Covers

/-- Sum the actual joint ball masses. No measurability assumption on S is required. -/
theorem ScaleBound.mass_le (b : ScaleBound Q θ D t N) (hc : BallCover S t K) :
    jointOutputMeasure Q.ξ Q.out S ≤
      ENNReal.ofReal (K * (D * t ^ ((m : ℝ) * k - θ) * N)) := by
  obtain ⟨F, hF, hS⟩ := hc
  have ht := b.pos
  have hD := b.direction_nonneg
  have hN := b.output_nonneg
  calc
    _ ≤ ∑ x ∈ F, jointOutputMeasure Q.ξ Q.out (Metric.closedBall x t) :=
      (measure_mono hS).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ F, ENNReal.ofReal (D * t ^ ((m : ℝ) * k - θ) * N) :=
      Finset.sum_le_sum fun x _ ↦ b.joint_ball_le x
    _ = ENNReal.ofReal ((F.card : ℝ) * (D * t ^ ((m : ℝ) * k - θ) * N)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF (by positivity))

/-! ### Rank and spatial mass at R -/

/-- The first estimate in (2.10), with K counting balls including the inverse loss. -/
theorem ScaleBound.rank_le (b : ScaleBound Q θ D R N)
    (hc : BallCover S R (K * R ^ (-((m : ℝ) * k + m - h - 1)))) :
    jointOutputMeasure Q.ξ Q.out S ≤
      ENNReal.ofReal (K * D * R ^ ((h : ℝ) + 1 - m - θ) * N) := by
  refine (b.mass_le hc).trans_eq (congrArg ENNReal.ofReal ?_)
  have he : R ^ (-((m : ℝ) * k + m - h - 1)) * R ^ ((m : ℝ) * k - θ) =
      R ^ ((h : ℝ) + 1 - m - θ) := by
    rw [← Real.rpow_add b.pos]
    congr 1
    ring
  rw [← he]
  ring

/-- Use the product record only after bounding the sample mass. The single θ
loss is the one in the direction bound. No division by N is needed. -/
theorem ScaleBound.spatial_le (b : ScaleBound Q θ D R N)
    (hc : BallCover S R (K * R ^ (-((m : ℝ) * k + m - h - 1))))
    {X L z δ : ℝ} (hX : 0 ≤ X) (hδ : 0 < δ)
    (hmass : ENNReal.ofReal δ ≤ jointOutputMeasure Q.ξ Q.out S)
    (hprod : X * N ≤ L * R ^ z) :
    X ≤ (K * D * L / δ) * R ^ (z - m - θ + h + 1) := by
  have hR := b.pos
  have hD := b.direction_nonneg
  have hN := b.output_nonneg
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans hc.choose_spec.1) (by positivity)
  have hlo : δ ≤ K * D * R ^ ((h : ℝ) + 1 - m - θ) * N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hmass.trans (b.rank_le hc))
  apply le_of_mul_le_mul_right _ hδ
  calc
    X * δ ≤ X * (K * D * R ^ ((h : ℝ) + 1 - m - θ) * N) :=
      mul_le_mul_of_nonneg_left hlo hX
    _ = (K * D * R ^ ((h : ℝ) + 1 - m - θ)) * (X * N) := by ring
    _ ≤ (K * D * R ^ ((h : ℝ) + 1 - m - θ)) * (L * R ^ z) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      have he : R ^ (z - m - θ + h + 1) = R ^ ((h : ℝ) + 1 - m - θ) * R ^ z := by
        rw [← Real.rpow_add hR]
        congr 1
        ring
      rw [he]
      field_simp

/-! ### The sheared count and the gain in (2.11) -/

theorem shear_gain (h : ℕ) (ht : 0 < t) (hR : 0 < R) (hH : H = t / R) :
    (H / t) ^ (-(h : ℝ)) = R ^ h := by
  have he : H / t = R⁻¹ := by rw [hH]; field_simp
  rw [he, Real.inv_rpow hR.le, Real.rpow_neg hR.le, inv_inv, Real.rpow_natCast]

/-- The mass estimate divided by the product of the side lengths. -/
theorem ScaleBound.shear_ratio_le (b : ScaleBound Q θ D t N)
    (hR : 0 < R) (hH : H = t / R)
    (hc : BallCover S t (K * (H / t) ^ ((m : ℝ) * k - h))) :
    (jointOutputMeasure Q.ξ Q.out S).toReal / (H ^ (m * k) * t ^ m) ≤
      K * D * R ^ h * t ^ (-(m : ℝ) - θ) * N := by
  have ht := b.pos
  have hD := b.direction_nonneg
  have hN := b.output_nonneg
  have hHp : 0 < H := hH.symm ▸ div_pos ht hR
  have hM : 0 ≤ K * (H / t) ^ ((m : ℝ) * k - h) :=
    (Nat.cast_nonneg _).trans hc.choose_spec.1
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (b.mass_le hc)
  rw [ENNReal.toReal_ofReal (mul_nonneg hM (by positivity))] at hm
  refine (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ H ^ (m * k) * t ^ m)).trans_eq ?_
  have he : (H / t) ^ ((m : ℝ) * k - h) = H ^ (m * k) / t ^ (m * k) * R ^ h := by
    rw [sub_eq_add_neg, Real.rpow_add (div_pos hHp ht), shear_gain h ht hR hH,
      Real.div_rpow hHp.le ht.le, ← Nat.cast_mul, Real.rpow_natCast, Real.rpow_natCast]
  have hd : t ^ ((m : ℝ) * k - θ) = t ^ (m * k) * t ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, ← Nat.cast_mul, Real.rpow_natCast]
  have hv : t ^ (-(m : ℝ) - θ) = (t ^ m)⁻¹ * t ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [he, hd, hv]
  field_simp

/-! ### Refining the inverse images to balls of the original radius -/

abbrev Coord (k m : ℕ) := (Fin m × Fin k) ⊕ Fin m

def coord (p : Point k m) : Coord k m → ℝ :=
  Sum.elim (fun ij ↦ p.1 ij.1 ij.2) (fun i ↦ p.2 i)

theorem coord_le_dist (x y : Point k m) (i : Coord k m) :
    |coord x i - coord y i| ≤ dist x y := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  cases i with
  | inl ij =>
    apply le_max_of_le_left
    rw [← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm (i := ij.1) (j := ij.2) (x.1 - y.1)
  | inr i =>
    apply le_max_of_le_right
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x.2 - y.2) i

theorem dist_le_of_coord {x y : Point k m} {r : ℝ} (hr : 0 ≤ r)
    (hxy : ∀ i, |coord x i - coord y i| ≤ r) :
    dist x y ≤ (Real.sqrt m + 1) * r := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_mul, one_mul]
  apply max_le
  · refine le_trans ((Matrix.norm_le_iff hr).mpr ?_) (le_add_of_nonneg_left (by positivity))
    intro i j
    rw [Real.norm_eq_abs]
    exact hxy (.inl (i, j))
  · refine le_trans ?_ (le_add_of_nonneg_right hr)
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i : Fin m, ‖(x.2 - y.2) i‖ ^ 2 ≤ ∑ _i : Fin m, r ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs]
      exact hxy (.inr i)
    simpa [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hr] using Real.sqrt_le_sqrt hs

/-- Polynomial cost of covering a joint ball of radius C t by balls of radius t. -/
def refineCost (k m : ℕ) (C : ℝ) : ℝ :=
  (2 * C * (Real.sqrt m + 1) + 1) ^ (m * k + m)

theorem joint_ball_cover (x : Point k m) (ht : 0 < t) (hC : 0 ≤ C) :
    BallCover (Metric.closedBall x (C * t)) t (refineCost k m C) := by
  have ha : 0 < Real.sqrt m + 1 := by positivity
  apply (BallCover.of_grid (fun _ ↦ ()) coord (coord x) (div_pos ht ha)
    (mul_nonneg hC ht.le) ?_ ?_).mono
  · have he : 2 * (C * t) / (t / (Real.sqrt m + 1)) = 2 * C * (Real.sqrt m + 1) := by
      field_simp
    simp [he, Coord, refineCost]
  · intro y hy i
    exact (coord_le_dist y x i).trans hy
  · intro y _ z _ _ hyz
    exact (dist_le_of_coord (div_pos ht ha).le hyz).trans_eq (mul_div_cancel₀ t ha.ne')

/-- Recover radius t after a uniform inverse estimate with loss C. -/
theorem BallCover.refine_joint {M : ℝ} (hc : BallCover S (C * t) (K * M))
    (ht : 0 < t) (hC : 0 ≤ C) :
    BallCover S t (K * refineCost k m C * M) := by
  rw [mul_right_comm K]
  exact hc.refine (by unfold refineCost; positivity) (fun x ↦ joint_ball_cover x ht hC)

/-- Retained cells can be arbitrary sets. Only pairs of samples in the same cell
must satisfy the inverse bound. -/
theorem rank_cover_of_cells {ι : Type*} (F : Finset ι) (cell : ι → Set (Point k m))
    (hR : 0 < R) (hC : 0 ≤ C)
    (hcard : (F.card : ℝ) ≤ K * R ^ (-((m : ℝ) * k + m - h - 1)))
    (hcov : S ⊆ ⋃ i ∈ F, cell i)
    (hinv : ∀ i ∈ F, ∀ x ∈ S ∩ cell i, ∀ y ∈ S ∩ cell i, dist x y ≤ C * R) :
    BallCover S R (K * refineCost k m C * R ^ (-((m : ℝ) * k + m - h - 1))) :=
  (BallCover.of_cells F cell hcard hcov hinv).refine_joint hR hC

/-- Both parts of (2.10) from a retained-cell cover and a uniform inverse bound. -/
theorem ScaleBound.rank_of_cells (b : ScaleBound Q θ D R N)
    {ι : Type*} (F : Finset ι) (cell : ι → Set (Point k m)) (hC : 0 ≤ C)
    (hcard : (F.card : ℝ) ≤ K * R ^ (-((m : ℝ) * k + m - h - 1)))
    (hcov : S ⊆ ⋃ i ∈ F, cell i)
    (hinv : ∀ i ∈ F, ∀ x ∈ S ∩ cell i, ∀ y ∈ S ∩ cell i, dist x y ≤ C * R)
    {X L z δ : ℝ} (hX : 0 ≤ X) (hδ : 0 < δ)
    (hmass : ENNReal.ofReal δ ≤ jointOutputMeasure Q.ξ Q.out S)
    (hprod : X * N ≤ L * R ^ z) :
    jointOutputMeasure Q.ξ Q.out S ≤
      ENNReal.ofReal (K * refineCost k m C * D * R ^ ((h : ℝ) + 1 - m - θ) * N) ∧
    X ≤ (K * refineCost k m C * D * L / δ) * R ^ (z - m - θ + h + 1) := by
  have hc := rank_cover_of_cells F cell b.pos hC hcard hcov hinv
  exact ⟨b.rank_le hc, b.spatial_le hc hX hδ hmass hprod⟩

/-! ### Retained coordinates and the inverse estimate -/

/-- The minor deletes h matrix entries and one output coordinate. Every row
whose output is retained must retain all its matrix entries. -/
structure Retained (k m h : ℕ) where
  entries : Finset (Fin m × Fin k)
  rows : Finset (Fin m)
  entry_count : entries.card + h = m * k
  row_count : rows.card + 1 = m
  intact : ∀ i ∈ rows, ∀ j, (i, j) ∈ entries

namespace Retained

/-- Retain everything except the selected output row coordinate i and the
selected matrix entries in that same row. This includes the case h = 0. -/
def delete (i : Fin m) (cols : Finset (Fin k)) : Retained k m cols.card where
  entries := Finset.univ \ cols.image (fun j ↦ (i, j))
  rows := Finset.univ.erase i
  entry_count := by
    have hinj : Function.Injective (fun j : Fin k ↦ (i, j)) := fun _ _ he ↦ congrArg Prod.snd he
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (cols.image (fun j ↦ (i, j))))
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] using hc
  row_count := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i)
  intact := by
    intro r hr j
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp hr).1 (congrArg Prod.fst he.symm)

variable {P : Type*} {piece : Point k m → P} {ε B : ℝ} (L : Retained k m h)

abbrev Index := (↥L.entries) ⊕ (↥L.rows)

def project (x : Point k m) : L.Index → ℝ :=
  Sum.elim (fun ij ↦ x.1 ij.val.1 ij.val.2) (fun i ↦ x.2 i.val)

theorem card_index : (Fintype.card L.Index : ℝ) = (m : ℝ) * k + m - h - 1 := by
  have he : (L.entries.card : ℝ) + h = (m : ℝ) * k := by exact_mod_cast L.entry_count
  have hr : (L.rows.card : ℝ) + 1 = m := by exact_mod_cast L.row_count
  simp only [Index, Fintype.card_sum, Fintype.card_coe, Nat.cast_add]
  linarith

/-- The additive error ε represents the small Taylor residual. The projected
distance is the maximum coordinate discrepancy on the retained set. -/
def InverseOn (piece : Point k m → P) (S : Set (Point k m)) (C ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, piece x = piece y →
    dist x y ≤ C * (dist (L.project x) (L.project y) + ε)

variable {L}

theorem InverseOn.dist_le (hinv : L.InverseOn piece S C ε) (hC : 0 ≤ C)
    {x y : Point k m} (hx : x ∈ S) (hy : y ∈ S) (hp : piece x = piece y)
    {r : ℝ} (hr : 0 ≤ r) (hxy : ∀ i, |L.project x i - L.project y i| ≤ r) :
    dist x y ≤ C * (r + ε) := by
  refine (hinv x hx y hy hp).trans (mul_le_mul_of_nonneg_left ?_ hC)
  gcongr
  exact (dist_pi_le_iff hr).mpr fun i ↦ by rw [Real.dist_eq]; exact hxy i

/-- The bounded sample set and the inverse estimate suffice for the rank cover.
The factors in front of the scale power count the pieces, the bounded chart
width, and the cost of the inverse estimate respectively. -/
theorem InverseOn.rank_cover [Fintype P] (hinv : L.InverseOn piece S C ε)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : S ⊆ Metric.closedBall 0 B)
    (hR : 0 < R) (hR1 : R ≤ 1) (hε : ε ≤ R) :
    BallCover S R (((Fintype.card P : ℝ) * (2 * B + 1) ^ Fintype.card L.Index *
      refineCost k m (2 * C)) * R ^ (-((m : ℝ) * k + m - h - 1))) := by
  have hbox : ∀ x ∈ S, ∀ i, |L.project x i - (0 : L.Index → ℝ) i| ≤ B := by
    intro x hx i
    cases i with
    | inl ij => exact (coord_le_dist x 0 (.inl ij.val)).trans (hS hx)
    | inr i => exact (coord_le_dist x 0 (.inr i.val)).trans (hS hx)
  have hc : BallCover S (2 * C * R)
      ((Fintype.card P : ℝ) * (2 * B / R + 1) ^ Fintype.card L.Index) := by
    refine BallCover.of_grid piece L.project 0 hR hB hbox fun x hx y hy hp hxy ↦ ?_
    exact (hinv.dist_le hC hx hy hp hR.le hxy).trans (by nlinarith)
  apply BallCover.refine_joint _ hR (by positivity : 0 ≤ 2 * C)
  apply hc.mono
  rw [← L.card_index, Real.rpow_neg hR.le, Real.rpow_natCast, mul_assoc, ← div_eq_mul_inv,
    ← div_pow]
  have he : 2 * B / R + 1 ≤ (2 * B + 1) / R := by
    rw [div_add_one hR.ne']
    gcongr
  gcongr

end Retained

/-! ### Subdivision of a sheared box -/

/-- Change to the variable v = u + A y at a fixed horizontal center y. -/
def shear (y : E k) (x : Point k m) : Point k m :=
  (x.1, x.2 + Matrix.toEuclideanLin x.1 y)

/-- The center a is expressed in the sheared coordinates (A,v). The matrix
factor is an entrywise box and the output factor is a Euclidean ball. -/
def shearBox (y : E k) (a : Point k m) (H t : ℝ) : Set (Point k m) :=
  shear y ⁻¹' (Metric.closedBall a.1 H ×ˢ Metric.closedBall a.2 t)

namespace Retained

variable {L : Retained k m h} {P : Type*} {piece : Point k m → P} {ε : ℝ}
    {y : E k} {a x z : Point k m}

/-- The intact row condition lets the matrix cell control the retained u rows
even though only v was restricted in the output factor of the box. -/
theorem shear_project_le (hx : x ∈ shearBox y a H t) (hz : z ∈ shearBox y a H t)
    (ht : 0 < t)
    (he : ∀ ij : L.entries, |x.1 ij.val.1 ij.val.2 - z.1 ij.val.1 ij.val.2| ≤ t)
    (i : L.Index) :
    |L.project x i - L.project z i| ≤ (2 + ∑ j, |y j|) * t := by
  cases i with
  | inl ij =>
    refine (he ij).trans (le_mul_of_one_le_left ht.le ?_)
    linarith [show 0 ≤ ∑ j, |y j| by positivity]
  | inr i =>
    have hv : dist (shear y x).2 (shear y z).2 ≤ 2 * t := by
      rw [two_mul]
      exact (dist_triangle_right _ _ a.2).trans (add_le_add hx.2 hz.2)
    have hu : |(shear y x).2 i.val - (shear y z).2 i.val| ≤ 2 * t := by
      rw [dist_eq_norm] at hv
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ((shear y x).2 - (shear y z).2) i.val).trans hv
    have hm : |(Matrix.toEuclideanLin x.1 y) i.val - (Matrix.toEuclideanLin z.1 y) i.val| ≤
        t * ∑ j, |y j| := by
      change |(∑ j, x.1 i.val j * y j) - ∑ j, z.1 i.val j * y j| ≤ _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (he ⟨(i.val, j), L.intact i.val i.prop j⟩) (abs_nonneg _)
    change |(x.2 i.val + (Matrix.toEuclideanLin x.1 y) i.val) -
      (z.2 i.val + (Matrix.toEuclideanLin z.1 y) i.val)| ≤ _ at hu
    change |x.2 i.val - z.2 i.val| ≤ _
    rw [abs_le] at hu hm ⊢
    constructor <;> linarith

/-- Subdivide only the retained matrix entries, then use the inverse estimate
on each piece and refine to joint balls at the original scale t. -/
theorem InverseOn.shear_cover [Fintype P] (hinv : L.InverseOn piece S C ε)
    (hC : 0 ≤ C) (hε : ε ≤ t) (ht : 0 < t) (htH : t ≤ H) (y : E k) (a : Point k m) :
    BallCover (S ∩ shearBox y a H t) t
      (((Fintype.card P : ℝ) * 3 ^ L.entries.card * refineCost k m (C * (3 + ∑ j, |y j|))) *
        (H / t) ^ ((m : ℝ) * k - h)) := by
  let f : Point k m → (↥L.entries) → ℝ := fun x ij ↦ x.1 ij.val.1 ij.val.2
  have hbox : ∀ x ∈ S ∩ shearBox y a H t, ∀ ij, |f x ij - f a ij| ≤ H := by
    intro x hx ij
    have hd : dist x.1 a.1 ≤ H := hx.2.1
    rw [dist_eq_norm] at hd
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (i := ij.val.1) (j := ij.val.2) (x.1 - a.1)).trans hd
  have hcost : 0 ≤ C * (3 + ∑ j, |y j|) := by positivity
  apply BallCover.refine_joint _ ht hcost
  apply (BallCover.of_grid piece f (f a) ht (ht.le.trans htH) hbox ?_).mono
  · have he : (m : ℝ) * k - h = L.entries.card := by
      apply sub_eq_iff_eq_add.mpr
      exact_mod_cast L.entry_count.symm
    rw [he, Real.rpow_natCast, Fintype.card_coe, mul_assoc, ← mul_pow]
    have hle : 2 * H / t + 1 ≤ 3 * (H / t) := by
      rw [mul_div_assoc]
      linarith [(one_le_div ht).mpr htH]
    have hH := ht.trans_le htH
    gcongr
  · intro x hx z hz hp he
    have hd := hinv.dist_le hC hx.1 hz.1 hp (by positivity)
      (shear_project_le (L := L) hx.2 hz.2 ht he)
    refine hd.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith

/-- A single covering constant works for all horizontal centers of norm at
most B and all box centers a. -/
theorem InverseOn.shear_cover_uniform [Fintype P] (hinv : L.InverseOn piece S C ε)
    (hC : 0 ≤ C) (hε : ε ≤ t) (ht : 0 < t) (htH : t ≤ H)
    {B : ℝ} (hy : ‖y‖ ≤ B) (a : Point k m) :
    BallCover (S ∩ shearBox y a H t) t
      (((Fintype.card P : ℝ) * 3 ^ L.entries.card * refineCost k m (C * (3 + k * B))) *
        (H / t) ^ ((m : ℝ) * k - h)) := by
  have hsum : ∑ j, |y j| ≤ k * B := by
    calc
      _ ≤ ∑ _j : Fin k, B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y j).trans hy
      _ = _ := by simp
  apply (hinv.shear_cover hC hε ht htH y a).mono
  have hH := ht.trans_le htH
  unfold refineCost
  gcongr

end Retained

/-! ### Actual volume of the sheared box -/

/-- Translation of each output fiber preserves matrix times output volume.
In fact the matrix factor can be any s-finite measure. -/
theorem shear_measurePreserving (μ : Measure (Mat k m)) [SFinite μ] (y : E k) :
    MeasurePreserving (shear y) (μ.prod volume) (μ.prod volume) := by
  have hc : Continuous (fun p : Point k m ↦ p.2 + Matrix.toEuclideanLin p.1 y) := by
    have h : Continuous (fun p : Point k m ↦ PA p.1 (-y, p.2)) :=
      continuous_PA.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    simpa only [PA, map_neg, sub_neg_eq_add] using h
  exact MeasurePreserving.skew_product
    (g := fun A u ↦ u + Matrix.toEuclideanLin A y) (MeasurePreserving.id μ)
    hc.measurable (ae_of_all _ fun A ↦ map_add_right_eq_self volume (Matrix.toEuclideanLin A y))

private local instance matrixHaar :
    @Measure.IsAddHaarMeasure (Mat k m)
      (inferInstance : NormedAddCommGroup (Mat k m)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume k m) := by
  let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m := Matrix.ofLinearEquiv ℝ
  exact e.toContinuousLinearEquiv.isAddHaarMeasure_map volume

/-- Volume of the two unit factors of a box. -/
def unitVolume (k m : ℕ) : ℝ :=
  (matrixVolume k m).real (Metric.closedBall 0 1) *
    (volume : Measure (E m)).real (Metric.closedBall 0 1)

theorem unitVolume_pos (k m : ℕ) : 0 < unitVolume k m := by
  apply mul_pos
  · exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos (matrixVolume k m) 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  · exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos (volume : Measure (E m)) 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne

theorem shearBox_volume (y : E k) (a : Point k m) (hH : 0 ≤ H) (ht : 0 ≤ t) :
    ((matrixVolume k m).prod volume).real (shearBox y a H t) =
      unitVolume k m * (H ^ (m * k) * t ^ m) := by
  have hdim : Module.finrank ℝ (Mat k m) = m * k := by rw [Module.finrank_matrix]; simp
  have hout : Module.finrank ℝ (E m) = m := by simp
  have hsm : MeasurableSet (Metric.closedBall a.1 H ×ˢ Metric.closedBall a.2 t) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have : SFinite (matrixVolume k m) := by unfold matrixVolume; infer_instance
  have hpres := shear_measurePreserving (matrixVolume k m) y
  rw [shearBox, hpres.measureReal_preimage hsm.nullMeasurableSet,
    measureReal_prod_prod, Measure.addHaar_real_closedBall' _ _ hH,
    Measure.addHaar_real_closedBall' _ _ ht, hdim, hout, unitVolume]
  ring

/-- The sample density in a sheared box, using actual product Lebesgue volume.
Only the portion in S is counted in the numerator. -/
theorem ScaleBound.shear_density_le (b : ScaleBound Q θ D t N)
    (y : E k) (a : Point k m) (hR : 0 < R) (hH : H = t / R)
    (hc : BallCover (S ∩ shearBox y a H t) t (K * (H / t) ^ ((m : ℝ) * k - h))) :
    (jointOutputMeasure Q.ξ Q.out (S ∩ shearBox y a H t)).toReal /
        ((matrixVolume k m).prod volume).real (shearBox y a H t) ≤
      K * D * R ^ h * t ^ (-(m : ℝ) - θ) * N / unitVolume k m := by
  have hHp : 0 < H := hH.symm ▸ div_pos b.pos hR
  rw [shearBox_volume y a hHp.le b.pos.le, mul_comm (unitVolume k m), ← div_div]
  exact div_le_div_of_nonneg_right (b.shear_ratio_le hR hH hc) (unitVolume_pos k m).le

/-- Counting conclusion of (2.11) directly from the piecewise inverse.
The loss depends on the horizontal center only through its coordinate 1-norm. -/
theorem ScaleBound.shear_density_of_inverse (b : ScaleBound Q θ D t N)
    {L : Retained k m h} {P : Type*} [Fintype P] {piece : Point k m → P} {ε : ℝ}
    (hinv : L.InverseOn piece S C ε) (hC : 0 ≤ C) (hε : ε ≤ t)
    (y : E k) (a : Point k m) (hR : 0 < R) (hR1 : R ≤ 1) (hH : H = t / R) :
    (jointOutputMeasure Q.ξ Q.out (S ∩ shearBox y a H t)).toReal /
        ((matrixVolume k m).prod volume).real (shearBox y a H t) ≤
      ((Fintype.card P : ℝ) * 3 ^ L.entries.card * refineCost k m (C * (3 + ∑ j, |y j|))) *
        D * R ^ h * t ^ (-(m : ℝ) - θ) * N / unitVolume k m := by
  have htH : t ≤ H := hH.symm ▸ (le_div_iff₀ hR).mpr (mul_le_of_le_one_right b.pos.le hR1)
  exact b.shear_density_le y a hR hH (hinv.shear_cover hC hε b.pos htH y a)

/-! ### Passing a finite box estimate to the samples -/

theorem measurableSet_shearBox (y : E k) (a : Point k m) (H t : ℝ) :
    MeasurableSet (shearBox y a H t) :=
  (shear_measurePreserving (0 : Measure (Mat k m)) y).measurable
    (measurableSet_closedBall.prod measurableSet_closedBall)

/-- A finite sum of weighted box indicators majorizing g on S transfers the
volume sum to the test integral. The boxes need not be disjoint. -/
theorem ScaleBound.shear_integral_le (b : ScaleBound Q θ D t N)
    (hS : MeasurableSet S) (hR : 0 < R) (hH : H = t / R)
    {ι : Type*} (F : Finset ι) (y : ι → E k) (a : ι → Point k m) (w : ι → ℝ)
    (hw : ∀ j ∈ F, 0 ≤ w j)
    (hc : ∀ j ∈ F, BallCover (S ∩ shearBox (y j) (a j) H t) t
      (K * (H / t) ^ ((m : ℝ) * k - h)))
    {g : Point k m → ℝ} (hg : Measurable g) (hg0 : ∀ x ∈ S, 0 ≤ g x)
    (hmajor : ∀ x ∈ S, g x ≤ ∑ j ∈ F,
      (shearBox (y j) (a j) H t).indicator (fun _ ↦ w j) x) :
    IntegrableOn g S (jointOutputMeasure Q.ξ Q.out) ∧
      (∫ x in S, g x ∂jointOutputMeasure Q.ξ Q.out) ≤
        (K * D * R ^ h * t ^ (-(m : ℝ) - θ) * N / unitVolume k m) *
          ∑ j ∈ F, ((matrixVolume k m).prod volume).real (shearBox (y j) (a j) H t) * w j := by
  let μ := jointOutputMeasure Q.ξ Q.out
  let box := fun j ↦ shearBox (y j) (a j) H t
  let major := fun j ↦ (box j).indicator (fun _ ↦ w j)
  have hmeas : ∀ j, MeasurableSet (box j) := fun j ↦ measurableSet_shearBox _ _ _ _
  have hi : ∀ j ∈ F, Integrable (major j) (μ.restrict S) := by
    intro j hj
    apply (integrable_indicator_iff (hmeas j)).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply (hmeas j), inter_comm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b.mass_le (hc j hj))
  have hsum := integrable_finsetSum F hi
  have hle : ∀ᵐ x ∂μ.restrict S, g x ≤ ∑ j ∈ F, major j x :=
    (ae_restrict_mem hS).mono hmajor
  have hgi := hsum.mono_nonneg hg.aestronglyMeasurable ((ae_restrict_mem hS).mono hg0) hle
  refine ⟨hgi, (integral_mono_ae hgi hsum hle).trans ?_⟩
  rw [integral_finsetSum F hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  unfold major
  rw [integral_indicator_const _ (hmeas j), smul_eq_mul,
    measureReal_restrict_apply (hmeas j), inter_comm, ← mul_assoc]
  have hpos : 0 < ((matrixVolume k m).prod volume).real (box j) := by
    have ht := b.pos
    have hHp : 0 < H := hH.symm ▸ div_pos ht hR
    unfold box
    rw [shearBox_volume (y j) (a j) hHp.le ht.le]
    exact mul_pos (unitVolume_pos k m) (by positivity)
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hpos).mp (b.shear_density_le _ _ hR hH (hc j hj))) (hw j hj)

/-- Finite square-sum version of (2.11). The analytic inputs are the pointwise
box majorant and its volume bound. The direction loss θ enters through the
density, and the product record combines the two ball masses at scale t. -/
theorem ScaleBound.shear_sum_sq_le (b : ScaleBound Q θ D t N)
    (hS : MeasurableSet S) (hR : 0 < R) (hH : H = t / R) (hK : 0 ≤ K)
    {ι κ : Type*} (F : Finset ι) (y : ι → E k) (a : ι → Point k m) (w : ι → ℝ)
    (hw : ∀ j ∈ F, 0 ≤ w j)
    (hc : ∀ j ∈ F, BallCover (S ∩ shearBox (y j) (a j) H t) t
      (K * (H / t) ^ ((m : ℝ) * k - h)))
    (J : Finset κ) (G : κ → Point k m → ℝ) (hG : ∀ q ∈ J, Measurable (G q))
    (hmajor : ∀ x ∈ S, ∑ q ∈ J, |G q x| ^ 2 ≤ ∑ j ∈ F,
      (shearBox (y j) (a j) H t).indicator (fun _ ↦ w j) x)
    {A X L z : ℝ} {i : ℕ} (hA : 0 ≤ A)
    (hvol : (∑ j ∈ F, ((matrixVolume k m).prod volume).real (shearBox (y j) (a j) H t) * w j) ≤
      A * t ^ (-(m : ℝ) - 2 * i) * X)
    (hprod : X * N ≤ L * t ^ z) :
    IntegrableOn (fun x ↦ ∑ q ∈ J, |G q x| ^ 2) S (jointOutputMeasure Q.ξ Q.out) ∧
    (∫ x in S, ∑ q ∈ J, |G q x| ^ 2 ∂jointOutputMeasure Q.ξ Q.out) ≤
      K * D * A * L / unitVolume k m * R ^ h * t ^ (2 * ((z - θ) / 2 - m - i)) := by
  have hg : Measurable (fun x ↦ ∑ q ∈ J, |G q x| ^ 2) :=
    Finset.measurable_fun_sum J fun q hq ↦ (hG q hq).abs.pow_const 2
  obtain ⟨hi, hi'⟩ := b.shear_integral_le hS hR hH F y a w hw hc hg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hmajor
  have ht := b.pos
  have hD := b.direction_nonneg
  have hN := b.output_nonneg
  have hv := unitVolume_pos k m
  refine ⟨hi, hi'.trans ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans ?_)⟩
  let c := K * D * A / unitVolume k m * R ^ h
  have hc0 : 0 ≤ c := by unfold c; positivity
  calc
    _ = c * (t ^ (-(m : ℝ) - θ) * t ^ (-(m : ℝ) - 2 * i)) * (X * N) := by
      unfold c
      ring
    _ ≤ c * (t ^ (-(m : ℝ) - θ) * t ^ (-(m : ℝ) - 2 * i)) * (L * t ^ z) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      have he : t ^ (2 * ((z - θ) / 2 - m - i)) =
          t ^ (-(m : ℝ) - θ) * t ^ (-(m : ℝ) - 2 * i) * t ^ z := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1
        ring
      rw [he]
      unfold c
      ring

end NullSections.MinorCount
