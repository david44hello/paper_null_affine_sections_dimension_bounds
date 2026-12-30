-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.ColumnSplit
public import NullSections.Borel
public import NullSections.Density
public import NullSections.Size

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j : ℕ} {s B M : ℝ} {P : Chart k m}

private theorem pc_sfinite_matrixVolume (k m : ℕ) : SFinite (matrixVolume k m) := by
  unfold matrixVolume
  infer_instance

private theorem pc_secondCountable_mat (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

attribute [local instance] pc_sfinite_matrixVolume pc_secondCountable_mat

/-! Cells and their corners. -/

private abbrev pc_Cell (k m : ℕ) := (Fin k → ℤ) × (Fin m → ℤ)

private theorem pc_ball_mass {μ : Measure (Z k m)} (hs : 0 ≤ s) (hM : 0 < M)
    (h1 : μ univ ≤ ENNReal.ofReal M) (h2 : AllScaleBallBound μ s M) (x : Z k m) {ρ : ℝ}
    (hρ : 0 < ρ) : μ (Metric.closedBall x ρ) ≤ ENNReal.ofReal (M * ρ ^ s) := by
  rcases le_total ρ 1 with h | h
  · exact h2 ρ hρ h x
  · exact (measure_mono (subset_univ _)).trans (h1.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM.le (Real.one_le_rpow h hs))))

open Classical in
private def pc_corner (n : ℕ) (q : pc_Cell k m) : Z k m :=
  if h : (spatialCube (k := k) (m := m) n q).Nonempty then h.some else 0

private theorem pc_corner_mem (n : ℕ) (x : Z k m) :
    pc_corner n (spatialCell n x) ∈ spatialCube n (spatialCell n x) := by
  have h : (spatialCube (k := k) (m := m) n (spatialCell n x)).Nonempty := ⟨x, rfl⟩
  unfold pc_corner
  rw [dite_eq_left h]
  exact h.some_mem

private theorem pc_corner_dist (n : ℕ) (x : Z k m) :
    dist x (pc_corner n (spatialCell n x)) ≤ Real.sqrt (max k m) * side n :=
  spatialCube_dist_le rfl (pc_corner_mem n x)

private theorem pc_corner_fst (n : ℕ) (x : Z k m) :
    ‖x.1 - (pc_corner n (spatialCell n x)).1‖ ≤ Real.sqrt k * side n := by
  rw [← dist_eq_norm]
  exact outputCube_dist_le (j := n) (q := horizCell n x.1) rfl
    (congrArg Prod.fst (pc_corner_mem n x))

private theorem pc_cube_subset_ball (n : ℕ) (q : pc_Cell k m) :
    spatialCube n q ⊆ Metric.closedBall (pc_corner n q) (Real.sqrt (max k m) * side n) := by
  rintro x rfl
  exact pc_corner_dist n x

/-- The cells whose corner lies in a ball have total mass at most that of a larger ball. -/
private theorem pc_sum_near (μ : Measure (Z k m)) (n : ℕ) (c : Z k m) (ρ : ℝ) :
    ∑' q : pc_Cell k m, (open Classical in
      if dist (pc_corner n q) c ≤ ρ then μ (spatialCube n q) else 0) ≤
      μ (Metric.closedBall c (Real.sqrt (max k m) * side n + ρ)) := by
  classical
  let T (q : pc_Cell k m) : Set (Z k m) :=
    if dist (pc_corner n q) c ≤ ρ then spatialCube n q else ∅
  have hsub (q) : T q ⊆ spatialCube n q := by
    dsimp only [T]
    split_ifs
    · exact subset_rfl
    · exact empty_subset _
  have hm (q) : MeasurableSet (T q) := by
    dsimp only [T]
    split_ifs
    · exact measurableSet_spatialCube n q
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint T) := fun q q' h =>
    (spatialCube_disjoint h).mono (hsub q) (hsub q')
  calc
    _ = ∑' q, μ (T q) := by
      refine tsum_congr fun q => ?_
      dsimp only [T]
      split_ifs <;> simp
    _ = μ (⋃ q, T q) := (measure_iUnion hd hm).symm
    _ ≤ _ := by
      refine measure_mono (iUnion_subset fun q x hx => ?_)
      have hx' := pc_cube_subset_ball n q (hsub q hx)
      have hq : dist (pc_corner n q) c ≤ ρ := by
        by_contra h
        simp [T, h] at hx
      exact (dist_triangle _ _ _).trans (add_le_add hx' hq)

private theorem pc_sum_cubes (μ : Measure (Z k m)) (n : ℕ) :
    ∑' q : pc_Cell k m, μ (spatialCube n q) ≤ μ univ := by
  rw [← measure_iUnion (fun q q' h => spatialCube_disjoint h)
    (fun q => measurableSet_spatialCube n q)]
  exact measure_mono (subset_univ _)

/-- Replace the individual product measure by the two integrated masses. -/
private theorem pc_pointwise (μ : Measure (Z k m)) [SFinite μ] {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (n : ℕ) (J : pc_Cell k m → ℝ≥0∞) (D : Set (pc_Cell k m × pc_Cell k m))
    (hμ : ∀ q, μ (spatialCube n q) ≤ ENNReal.ofReal x) (S : Set (Z k m × Z k m))
    (hS : ∀ p ∈ S, ENNReal.ofReal a ≤ J (spatialCell n p.1) ∧
      ENNReal.ofReal a ≤ J (spatialCell n p.2) ∧ (spatialCell n p.1, spatialCell n p.2) ∈ D) :
    (μ.prod μ) S ≤ ENNReal.ofReal ((x/a)^2) *
      ∑' p : pc_Cell k m × pc_Cell k m, D.indicator (fun p => J p.1 * J p.2) p := by
  classical
  let G : Set (pc_Cell k m × pc_Cell k m) :=
    {p | ENNReal.ofReal a ≤ J p.1 ∧ ENNReal.ofReal a ≤ J p.2 ∧ p ∈ D}
  let T (p : pc_Cell k m × pc_Cell k m) : Set (Z k m × Z k m) :=
    if p ∈ G then spatialCube n p.1 ×ˢ spatialCube n p.2 else ∅
  have hsub : S ⊆ ⋃ p, T p := by
    intro p hp
    have hG : (spatialCell n p.1, spatialCell n p.2) ∈ G := hS p hp
    refine mem_iUnion.mpr ⟨(spatialCell n p.1, spatialCell n p.2), ?_⟩
    simp only [T, if_pos hG]
    exact ⟨rfl, rfl⟩
  rw [← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le T).trans (ENNReal.tsum_le_tsum fun p => ?_))
  by_cases hp : p ∈ G
  · simp only [T, if_pos hp]
    rw [indicator_of_mem hp.2.2, Measure.prod_prod]
    calc
      _ ≤ ENNReal.ofReal x * ENNReal.ofReal x := mul_le_mul' (hμ _) (hμ _)
      _ = ENNReal.ofReal ((x/a)^2) * (ENNReal.ofReal a * ENNReal.ofReal a) := by
        rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul ha.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := by
        gcongr
        · exact hp.1
        · exact hp.2.1
  · simp [T, hp]

/-- The free column is integrated first, at fixed cells and fixed remaining columns. -/
private theorem pc_tonelli {ι α β : Type*} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (J : ι → β → ℝ≥0∞)
    (hJ : ∀ q, Measurable (J q)) (D : ι → ι → Set (α × β)) (hD : ∀ q q', MeasurableSet (D q q'))
    (near : ι → ι → Prop) (b g T : ℝ≥0∞)
    (h1 : ∀ q q' f, μ {c | (c,f) ∈ D q q'} ≤ b) (hn : ∀ q q' z, z ∈ D q q' → near q q')
    (h2 : ∀ᵐ f ∂ν, ∀ q', ∑' q, (open Classical in if near q q' then J q f else 0) ≤ g)
    (h3 : ∫⁻ f, ∑' q, J q f ∂ν ≤ T) :
    ∫⁻ z, ∑' p : ι × ι, (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) z ∂(μ.prod ν) ≤
      b * g * T := by
  classical
  have hm : ∀ p : ι × ι,
      Measurable ((D p.1 p.2).indicator (fun z : α × β => J p.1 z.2 * J p.2 z.2)) := fun p =>
    (((hJ _).comp measurable_snd).mul ((hJ _).comp measurable_snd)).indicator (hD _ _)
  have hin (f : β) (p : ι × ι) :
      ∫⁻ c, (D p.1 p.2).indicator (fun z : α × β => J p.1 z.2 * J p.2 z.2) (c,f) ∂μ ≤
        b * ((if near p.1 p.2 then J p.1 f else 0) * J p.2 f) := by
    by_cases h : near p.1 p.2
    · rw [if_pos h]
      have hmS : MeasurableSet {c | (c,f) ∈ D p.1 p.2} := measurable_prodMk_right (hD _ _)
      calc
        _ = ∫⁻ c, ({c | (c,f) ∈ D p.1 p.2}).indicator (fun _ => J p.1 f * J p.2 f) c ∂μ := rfl
        _ = (J p.1 f * J p.2 f) * μ {c | (c,f) ∈ D p.1 p.2} := lintegral_indicator_const hmS _
        _ ≤ (J p.1 f * J p.2 f) * b := by gcongr; exact h1 _ _ _
        _ = _ := mul_comm _ _
    · have h0 : ∀ c, (D p.1 p.2).indicator (fun z : α × β => J p.1 z.2 * J p.2 z.2) (c,f) = 0 :=
        fun c => indicator_of_notMem (fun hz => h (hn _ _ _ hz)) _
      simp [h0]
  calc
    _ = ∫⁻ f, ∫⁻ c, ∑' p : ι × ι,
          (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) (c,f) ∂μ ∂ν :=
      lintegral_prod_symm' _ (by fun_prop)
    _ = ∫⁻ f, ∑' p : ι × ι, ∫⁻ c,
          (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) (c,f) ∂μ ∂ν := by
      refine lintegral_congr fun f => ?_
      exact lintegral_tsum fun p => ((hm p).comp measurable_prodMk_right).aemeasurable
    _ ≤ ∫⁻ f, b * g * ∑' q, J q f ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [h2] with f hf
      calc
        _ ≤ ∑' p : ι × ι, b * ((if near p.1 p.2 then J p.1 f else 0) * J p.2 f) :=
          ENNReal.tsum_le_tsum (hin f)
        _ = b * ∑' q', (∑' q, if near q q' then J q f else 0) * J q' f := by
          rw [ENNReal.tsum_mul_left, ENNReal.summable.tsum_prod' fun _ => ENNReal.summable]
          simp_rw [← ENNReal.tsum_mul_right]
          congr 1
          exact ENNReal.tsum_comm
        _ ≤ b * ∑' q', g * J q' f := by
          gcongr with q'
          exact hf q'
        _ = _ := by rw [ENNReal.tsum_mul_left, mul_assoc]
    _ = b * g * ∫⁻ f, ∑' q, J q f ∂ν := lintegral_const_mul _ (by fun_prop)
    _ ≤ _ := by gcongr

/-! Geometry of one shell. -/

private theorem pc_PA_lip (hB : 0 < B) : ∀ A ∈ matBox k m B, ∀ x y : Z k m,
    ‖PA A x - PA A y‖ ≤ (1 + B * (k : ℝ) * Real.sqrt m) * dist x y := by
  intro A hA x y
  have hdiff : PA A x - PA A y = (x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1) := by
    simp [PA, map_sub]; abel
  rw [hdiff]
  have h1 : ‖x.2 - y.2‖ ≤ dist x y := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  have h2 : ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ ≤
      B * (k : ℝ) * Real.sqrt m * dist x y := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ≤
        B * (k : ℝ) * dist x y := by
      intro i
      change |∑ l : Fin k, A i l * (x.1 - y.1) l| ≤ B * (k : ℝ) * dist x y
      calc |∑ l : Fin k, A i l * (x.1 - y.1) l|
          ≤ ∑ l : Fin k, |A i l * (x.1 - y.1) l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin k, B * dist x y := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            have hAil : |A i l| ≤ B := hA i l
            have hyl : |(x.1 - y.1) l| ≤ dist x y := by
              have hyl1 : ‖(x.1 - y.1) l‖ ≤ ‖x.1 - y.1‖ :=
                PiLp.norm_apply_le (x.1 - y.1) l
              have hyl2 : ‖x.1 - y.1‖ ≤ dist x y := by
                rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
              simpa [Real.norm_eq_abs] using hyl1.trans hyl2
            exact mul_le_mul hAil hyl (abs_nonneg _) hB.le
        _ = B * (k : ℝ) * dist x y := by simp; ring
    have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2 ≤
        (m : ℝ) * (B * (k : ℝ) * dist x y) ^ 2 := by
      calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2
          ≤ ∑ _i : Fin m, (B * (k : ℝ) * dist x y) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = _ := by simp
    calc √(∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2)
        ≤ √((m : ℝ) * (B * (k : ℝ) * dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt m * (B * (k : ℝ) * dist x y) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = B * (k : ℝ) * Real.sqrt m * dist x y := by ring
  calc ‖(x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1)‖
      ≤ ‖x.2 - y.2‖ + ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ := norm_sub_le _ _
    _ ≤ dist x y + B * (k : ℝ) * Real.sqrt m * dist x y := add_le_add h1 h2
    _ = (1 + B * (k : ℝ) * Real.sqrt m) * dist x y := by ring

private theorem pc_normal_norm (hk : 1 ≤ k) (V : Ortho k) : ‖normal hk V‖ = 1 := by
  rw [normal, LinearIsometryEquiv.norm_map]
  simp

/-- The three conditions pass from two points to the corners of their cells. -/
private theorem pc_geometry (k m : ℕ) (hk : 1 ≤ k) {B : ℝ} (hB : 0 < B) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Ortho k) (n i : ℕ) (δ : ℝ), 4*Real.sqrt k ≤ δ*2^i →
      ∀ A ∈ matBox k m B, ∀ x y : Z k m, 0 ≤ δ → ‖PA A y - PA A x‖ ≤ R*side n →
      side n*2^i ≤ ‖y.1-x.1‖ → dist x y ≤ R*(2^i*side n) →
      δ*‖y.1-x.1‖ ≤ |inner ℝ (normal hk V) (y.1-x.1)| →
      ‖PA A (pc_corner n (spatialCell n y)) - PA A (pc_corner n (spatialCell n x))‖ ≤ C*side n ∧
      δ*(2^i*side n)/2 ≤ |inner ℝ (normal hk V)
        ((pc_corner n (spatialCell n y)).1 - (pc_corner n (spatialCell n x)).1)| ∧
      dist (pc_corner n (spatialCell n x)) (pc_corner n (spatialCell n y)) ≤ C*(2^i*side n) := by
  let L := 1 + B * (k : ℝ) * Real.sqrt m
  let S := Real.sqrt (max k m)
  have hL : 0 ≤ L := by positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨R + 2*L*S + 2*S, by positivity, ?_⟩
  intro V n i δ hδ A hA x y hδ0 h1 h2 h3 h4
  have hr := side_pos n
  have hD : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  set c := pc_corner n (spatialCell n x) with hc
  set c' := pc_corner n (spatialCell n y) with hc'
  have hx : dist x c ≤ S * side n := pc_corner_dist n x
  have hy : dist y c' ≤ S * side n := pc_corner_dist n y
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ‖PA A y - PA A c'‖ ≤ L * (S * side n) :=
      (pc_PA_lip hB A hA y c').trans (mul_le_mul_of_nonneg_left hy hL)
    have e2 : ‖PA A x - PA A c‖ ≤ L * (S * side n) :=
      (pc_PA_lip hB A hA x c).trans (mul_le_mul_of_nonneg_left hx hL)
    have e3 : PA A c' - PA A c =
        (PA A y - PA A x) - (PA A y - PA A c') + (PA A x - PA A c) := by abel
    rw [e3]
    have e4 := norm_add_le ((PA A y - PA A x) - (PA A y - PA A c')) (PA A x - PA A c)
    have e5 := norm_sub_le (PA A y - PA A x) (PA A y - PA A c')
    have e6 : 0 ≤ S * side n := by positivity
    nlinarith
  · have f1 := pc_corner_fst n x
    have f2 := pc_corner_fst n y
    rw [← hc] at f1
    rw [← hc'] at f2
    have f3 : c'.1 - c.1 = (y.1 - x.1) - ((y.1 - c'.1) - (x.1 - c.1)) := by abel
    have f4 : |inner ℝ (normal hk V) ((y.1 - c'.1) - (x.1 - c.1))| ≤ 2*(Real.sqrt k*side n) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [pc_normal_norm, one_mul]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [f3, inner_sub_right]
    have f5 := abs_sub_abs_le_abs_sub (inner ℝ (normal hk V) (y.1 - x.1))
      (inner ℝ (normal hk V) ((y.1 - c'.1) - (x.1 - c.1)))
    have f6 : δ*(side n*2^i) ≤ δ*‖y.1-x.1‖ := mul_le_mul_of_nonneg_left h2 hδ0
    have f7 : 4*Real.sqrt k*side n ≤ δ*2^i*side n := mul_le_mul_of_nonneg_right hδ hr.le
    nlinarith
  · have g1 : dist c c' ≤ dist x c + dist x y + dist y c' := by
      have := dist_triangle4 c x y c'
      rwa [dist_comm c x] at this
    have g2 : S * side n ≤ S * (2^i * side n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hD) hS
    have g3 : 0 ≤ L * S * (2^i * side n) := by positivity
    nlinarith

/-- The free column of a matrix in the chart lies in a fixed box. -/
private theorem pc_free_box (hk : 1 ≤ k) (hB : 0 < B) (V : Ortho k) (A : Mat k m)
    (hA : A ∈ matBox k m B) (C : Mat 1 m) (hC : replaceColumns A V C = A) :
    C ∈ matBox 1 m (k*B) := by
  have h : freeColumns hk A V = C := by
    rw [← hC]
    exact freeColumns_replaceColumns hk A V C
  rw [← h]
  intro i l
  change |∑ r : Fin k, A i r * V.val r (Fin.castLE hk l)| ≤ _
  calc
    _ ≤ ∑ r : Fin k, |A i r * V.val r (Fin.castLE hk l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin k, B := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul]
      have hV : |V.val r (Fin.castLE hk l)| ≤ 1 := entry_norm_bound_of_unitary V.2 r _
      exact (mul_le_mul (hA i r) hV (abs_nonneg _) hB.le).trans_eq (mul_one B)
    _ = _ := by simp

/-- One shell of displacements at a fixed normal. Both conditional densities are
constant in the free column, which is integrated over a small ball. -/
theorem shell_cost (hk : 1 ≤ k) (hs : 0 < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B) (hz : ∀ A ∉ matBox k m B, P.σ A = 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Ortho k) (n i : ℕ) (a δ : ℝ), 0 < a → 0 < δ → δ ≤ 1 →
      4*Real.sqrt k ≤ δ*2^i →
      ∫⁻ A, ((P.σ A).prod (P.σ A)) {p | ENNReal.ofReal a ≤ hyperMass P V n (A,p.1) ∧
        ENNReal.ofReal a ≤ hyperMass P V n (A,p.2) ∧ ‖PA A p.2 - PA A p.1‖ ≤ R*side n ∧
        side n*2^i ≤ ‖p.2.1-p.1.1‖ ∧ dist p.1 p.2 ≤ R*(2^i*side n) ∧
        δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ∂P.ξ ≤
      ENNReal.ofReal (C*((2:ℝ)^i)^(-(m:ℝ))*δ^(-(m:ℝ))*(side n^s/a)^2*(2^i*side n)^s) := by
  classical
  obtain ⟨K, hK, hslab⟩ := column_slab k m hk
  obtain ⟨C₂, hC₂, hgeo⟩ := pc_geometry k m hk hB R hR
  let S₀ : ℝ := Real.sqrt (max k m) + 1
  have hS₀ : 0 < S₀ := by positivity
  let C₃ : ℝ := S₀ + C₂
  have hC₃ : 0 < C₃ := by positivity
  let W : ℝ := (matrixVolume 1 m (matBox 1 m (k*B))).toReal
  let T : ℝ := (matrixVolume k m (matBox k m B)).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  refine ⟨(M*S₀^s)^2 * (K*(2*C₂)^m) * ((W+1)*(M*C₃^s)) * (M*(T+1)), by positivity, ?_⟩
  intro V n i a δ ha hδ hδ1 hkδ
  have hr := side_pos n
  have hD : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hD0 : (0:ℝ) < 2^i := by positivity
  let t : ℝ := δ*(2^i*side n)/2
  have ht : 0 < t := by positivity
  -- almost every matrix is good for the full volume
  have hgood : ∀ᵐ A ∂matrixVolume k m,
      P.σ A univ ≤ ENNReal.ofReal M ∧ AllScaleBallBound (P.σ A) s M := by
    have h := hv.bounded.and hv.growth
    rw [hξ, matrixLaw, ae_restrict_iff' (measurableSet_matBox k m B)] at h
    filter_upwards [h] with A hA
    by_cases hbox : A ∈ matBox k m B
    · exact hA hbox
    · rw [hz A hbox]
      exact ⟨by simp, fun _ _ _ _ ↦ zero_le⟩
  obtain ⟨e, he, hrep⟩ := column_split (m := m) hk V
  have hes : MeasurePreserving e.symm
      ((matrixVolume 1 m).prod (matrixVolume (k-1) m)) (matrixVolume k m) := he.symm
  let φ (q : pc_Cell k m) (z : Mat 1 m × Mat (k-1) m) : ℝ≥0∞ := P.σ (e.symm z) (spatialCube n q)
  have hφ (q) : Measurable (φ q) :=
    (P.σ.measurable_coe (measurableSet_spatialCube n q)).comp e.symm.measurable
  let J (q : pc_Cell k m) (F : Mat (k-1) m) : ℝ≥0∞ := ∫⁻ C, φ q (C,F) ∂matrixVolume 1 m
  have hJ (q) : Measurable (J q) := (hφ q).lintegral_prod_left'
  let D (q q' : pc_Cell k m) : Set (Mat 1 m × Mat (k-1) m) :=
    {z | ‖PA (e.symm z) (pc_corner n q') - PA (e.symm z) (pc_corner n q)‖ ≤ C₂*side n ∧
      t ≤ |inner ℝ (normal hk V) ((pc_corner (m := m) n q').1 - (pc_corner n q).1)| ∧
      dist (pc_corner n q) (pc_corner n q') ≤ C₂*(2^i*side n)}
  have hDm (q q') : MeasurableSet (D q q') := by
    have hPA (x : Z k m) : Measurable (fun z : Mat 1 m × Mat (k-1) m => PA (e.symm z) x) :=
      (continuous_PA.comp (continuous_id.prodMk continuous_const)).measurable.comp e.symm.measurable
    exact (measurableSet_le ((hPA _).sub (hPA _)).norm measurable_const).inter
      ((MeasurableSet.const _).inter (MeasurableSet.const _))
  have hmain : ∫⁻ z, ∑' p : pc_Cell k m × pc_Cell k m,
      (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) z
        ∂((matrixVolume 1 m).prod (matrixVolume (k-1) m)) ≤
      ENNReal.ofReal (K*(C₂*side n/t)^m) * ENNReal.ofReal (W*(M*(C₃*(2^i*side n))^s)) *
        ENNReal.ofReal (M*T) := by
    refine pc_tonelli (matrixVolume 1 m) (matrixVolume (k-1) m) J hJ D hDm
      (fun q q' => dist (pc_corner (k := k) (m := m) n q) (pc_corner n q') ≤ C₂*(2^i*side n))
      _ _ _ ?_ (fun q q' z hz => hz.2.2) ?_ ?_
    · intro q q' F
      by_cases h : t ≤ |inner ℝ (normal hk V) ((pc_corner (m := m) n q').1 - (pc_corner n q).1)|
      · refine (measure_mono ?_).trans (hslab V (e.symm (0,F))
          ((pc_corner (m := m) n q').1 - (pc_corner n q).1)
          ((pc_corner (m := m) n q').2 - (pc_corner n q).2) (C₂*side n) t (by positivity) ht h)
        intro C hC
        have h1 := hC.1
        change ‖_ - Matrix.toEuclideanLin (replaceColumns (e.symm (0,F)) V C) _‖ ≤ _
        rw [hrep 0 C F]
        convert h1 using 2
        simp only [PA, map_sub]
        abel
      · have : {c | (c,F) ∈ D q q'} = ∅ := by
          ext C
          simp only [mem_empty_iff_false, iff_false]
          exact fun hC => h hC.2.1
        rw [this, measure_empty]
        exact zero_le
    · have hae : ∀ᵐ z ∂((matrixVolume (k-1) m).prod (matrixVolume 1 m)),
          P.σ (e.symm z.swap) univ ≤ ENNReal.ofReal M ∧
            AllScaleBallBound (P.σ (e.symm z.swap)) s M :=
        (hes.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hgood
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with F hF
      intro q'
      let ρ : ℝ := C₃*(2^i*side n)
      have hρ : 0 < ρ := by positivity
      calc
        _ = ∑' q, ∫⁻ C, (if dist (pc_corner (k := k) (m := m) n q) (pc_corner n q') ≤
              C₂*(2^i*side n) then φ q (C,F) else 0) ∂matrixVolume 1 m := by
          refine tsum_congr fun q => ?_
          split_ifs <;> simp [J]
        _ = ∫⁻ C, ∑' q, (if dist (pc_corner (k := k) (m := m) n q) (pc_corner n q') ≤
              C₂*(2^i*side n) then φ q (C,F) else 0) ∂matrixVolume 1 m := by
          refine (lintegral_tsum fun q => ?_).symm
          split_ifs
          · exact ((hφ q).comp measurable_prodMk_right).aemeasurable
          · exact aemeasurable_const
        _ ≤ ∫⁻ C, (matBox 1 m (k*B)).indicator (fun _ => ENNReal.ofReal (M*ρ^s)) C
              ∂matrixVolume 1 m := by
          refine lintegral_mono_ae ?_
          filter_upwards [hF] with C hC
          refine (pc_sum_near (P.σ (e.symm (C,F))) n (pc_corner n q') _).trans ?_
          by_cases hbox : e.symm (C,F) ∈ matBox k m B
          · rw [indicator_of_mem (pc_free_box hk hB V _ hbox C (hrep C C F))]
            refine (measure_mono (Metric.closedBall_subset_closedBall ?_)).trans
              (pc_ball_mass hs.le hM hC.1 hC.2 _ hρ)
            have h1 : side n ≤ 2^i*side n := le_mul_of_one_le_left hr.le hD
            have h2 : Real.sqrt (max k m) * side n ≤ S₀ * (2^i*side n) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 hr.le hS₀.le
            simp only [ρ, C₃]
            linarith
          · rw [hz _ hbox]
            simp
        _ = _ := by
          rw [lintegral_indicator_const (measurableSet_matBox 1 m _), mul_comm,
            ENNReal.ofReal_mul hW, ENNReal.ofReal_toReal (matrixVolume_matBox_lt_top 1 m _).ne]
    · calc
        _ = ∫⁻ F, ∫⁻ C, ∑' q, φ q (C,F) ∂matrixVolume 1 m ∂matrixVolume (k-1) m := by
          refine lintegral_congr fun F => ?_
          exact (lintegral_tsum fun q =>
            ((hφ q).comp measurable_prodMk_right).aemeasurable).symm
        _ = ∫⁻ z, ∑' q, φ q z ∂((matrixVolume 1 m).prod (matrixVolume (k-1) m)) :=
          (lintegral_prod_symm' (fun z => ∑' q, φ q z) (by fun_prop)).symm
        _ ≤ ∫⁻ z, P.σ (e.symm z) univ ∂((matrixVolume 1 m).prod (matrixVolume (k-1) m)) :=
          lintegral_mono fun z => pc_sum_cubes (P.σ (e.symm z)) n
        _ = ∫⁻ A, P.σ A univ ∂matrixVolume k m :=
          hes.lintegral_comp_emb e.symm.measurableEmbedding (fun A => P.σ A univ)
        _ ≤ ∫⁻ A, (matBox k m B).indicator (fun _ => ENNReal.ofReal M) A ∂matrixVolume k m := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with A hA
          by_cases hbox : A ∈ matBox k m B
          · rw [indicator_of_mem hbox]
            exact hA.1
          · rw [hz A hbox]
            simp
        _ = _ := by
          rw [lintegral_indicator_const (measurableSet_matBox k m _),
            ENNReal.ofReal_mul hM.le, ENNReal.ofReal_toReal (matrixVolume_matBox_lt_top k m _).ne]
  -- the pointwise comparison
  have hpt : ∀ᵐ z ∂((matrixVolume 1 m).prod (matrixVolume (k-1) m)),
      ((P.σ (e.symm z)).prod (P.σ (e.symm z)))
        {p | ENNReal.ofReal a ≤ hyperMass P V n (e.symm z,p.1) ∧
        ENNReal.ofReal a ≤ hyperMass P V n (e.symm z,p.2) ∧
        ‖PA (e.symm z) p.2 - PA (e.symm z) p.1‖ ≤ R*side n ∧
        side n*2^i ≤ ‖p.2.1-p.1.1‖ ∧ dist p.1 p.2 ≤ R*(2^i*side n) ∧
        δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ≤
      ENNReal.ofReal ((M*(S₀*side n)^s/a)^2) * ∑' p : pc_Cell k m × pc_Cell k m,
        (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) z := by
    filter_upwards [hes.quasiMeasurePreserving.ae hgood] with z hgz
    by_cases hbox : e.symm z ∈ matBox k m B
    · refine (pc_pointwise (P.σ (e.symm z)) ha (x := M*(S₀*side n)^s) (by positivity) n
        (fun q => J q z.2) {p | z ∈ D p.1 p.2} ?_ _ ?_).trans_eq ?_
      · intro q
        refine (measure_mono ((pc_cube_subset_ball n q).trans
          (Metric.closedBall_subset_closedBall ?_))).trans
          (pc_ball_mass hs.le hM hgz.1 hgz.2 (pc_corner n q) (by positivity))
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
      · rintro p ⟨h1, h2, h3, h4, h5, h6⟩
        have hhyper (x : Z k m) : hyperMass P V n (e.symm z, x) = J (spatialCell n x) z.2 := by
          refine lintegral_congr fun C => ?_
          change P.σ (replaceColumns (e.symm (z.1,z.2)) V C) _ = _
          rw [hrep]
        refine ⟨(hhyper p.1) ▸ h1, (hhyper p.2) ▸ h2, ?_⟩
        exact hgeo V n i δ hkδ (e.symm z) hbox p.1 p.2 hδ.le h3 h4 h5 h6
      · rfl
    · rw [hz _ hbox]
      simp
  calc
    _ ≤ ∫⁻ A, ((P.σ A).prod (P.σ A)) {p | ENNReal.ofReal a ≤ hyperMass P V n (A,p.1) ∧
        ENNReal.ofReal a ≤ hyperMass P V n (A,p.2) ∧ ‖PA A p.2 - PA A p.1‖ ≤ R*side n ∧
        side n*2^i ≤ ‖p.2.1-p.1.1‖ ∧ dist p.1 p.2 ≤ R*(2^i*side n) ∧
        δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ∂matrixVolume k m := by
      rw [hξ]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := (hes.lintegral_comp_emb e.symm.measurableEmbedding _).symm
    _ ≤ _ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((M*(S₀*side n)^s/a)^2) * ∫⁻ z, ∑' p : pc_Cell k m × pc_Cell k m,
        (D p.1 p.2).indicator (fun z => J p.1 z.2 * J p.2 z.2) z
          ∂((matrixVolume 1 m).prod (matrixVolume (k-1) m)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right hmain _
    _ = ENNReal.ofReal ((M*(S₀*side n)^s/a)^2 * ((K*(C₂*side n/t)^m) *
          (W*(M*(C₃*(2^i*side n))^s)) * (M*T))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : (S₀*side n)^s = S₀^s*side n^s := Real.mul_rpow hS₀.le hr.le
      have e2 : (C₃*(2^i*side n))^s = C₃^s*(2^i*side n)^s := Real.mul_rpow hC₃.le (by positivity)
      have e3 : (C₂*side n/t)^m = (2*C₂)^m*(((2:ℝ)^i)^(-(m:ℝ))*δ^(-(m:ℝ))) := by
        have e : C₂*side n/t = 2*C₂*(((2:ℝ)^i)⁻¹*δ⁻¹) := by
          simp only [t]
          field_simp
        rw [e, mul_pow (2*C₂), mul_pow (((2:ℝ)^i)⁻¹), inv_pow ((2:ℝ)^i), inv_pow δ,
          Real.rpow_neg hD0.le, Real.rpow_neg hδ.le, Real.rpow_natCast, Real.rpow_natCast]
      rw [e1, e2, e3]
      have e4 : W ≤ W+1 := by linarith
      have e5 : T ≤ T+1 := by linarith
      calc
        _ = ((M*S₀^s)^2 * (K*(2*C₂)^m) * (W*(M*C₃^s)) * (M*T)) * (((2:ℝ)^i)^(-(m:ℝ))*
            δ^(-(m:ℝ))*(side n^s/a)^2*(2^i*side n)^s) := by ring
        _ ≤ ((M*S₀^s)^2 * (K*(2*C₂)^m) * ((W+1)*(M*C₃^s)) * (M*(T+1))) * (((2:ℝ)^i)^(-(m:ℝ))*
            δ^(-(m:ℝ))*(side n^s/a)^2*(2^i*side n)^s) := by gcongr
        _ = _ := by ring

end NullSections
