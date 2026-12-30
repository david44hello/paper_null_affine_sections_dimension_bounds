-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, g i ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
    have h1 : ∀ i j, (g i - g j) ^ 2 = g i ^ 2 + g j ^ 2 - 2 * (g i * g j) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i ∈ s, ∑ _j ∈ s, g i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
      simp [Finset.mul_sum]
    have hb : ∑ _i ∈ s, ∑ j ∈ s, g j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, g j ^ 2 := by
      simp
    have hc : ∑ i ∈ s, ∑ j ∈ s, 2 * (g i * g j) = 2 * (∑ i ∈ s, g i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [ha, hb, hc]
    ring
  linarith

private lemma sq_sum_le_card_mul_sum_sq_ennreal {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 := by
  have hreal := sq_sum_le_card_mul_sum_sq_real s (fun i => (f i).toReal)
  have h1 := ENNReal.ofReal_le_ofReal hreal
  have hsum_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (f i).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hsq_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (f i).toReal ^ 2 := fun _ _ => sq_nonneg _
  rw [ENNReal.ofReal_pow (Finset.sum_nonneg hsum_nonneg),
    ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg hsq_nonneg] at h1
  have hL : (∑ i ∈ s, ENNReal.ofReal (f i).toReal) = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => ENNReal.ofReal_toReal (hf i hi)
  have hR : (∑ i ∈ s, ENNReal.ofReal ((f i).toReal ^ 2)) = ∑ i ∈ s, f i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf i hi)]
  rw [hL, hR] at h1
  exact h1

private lemma sq_lintegral_le_univ_mul_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂μ) ^ 2 ≤ μ univ * ∫⁻ ω, f ω ^ 2 ∂μ := by
  set A := ∫⁻ ω, f ω ∂μ
  set B := μ univ
  set C := ∫⁻ ω, f ω ^ 2 ∂μ
  by_cases hB0 : B = 0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hB0
    simp [A, B, hμ0]
  by_cases hCtop : C = ⊤
  · rw [hCtop, ENNReal.mul_top hB0]
    exact le_top
  have hBtop : B ≠ ⊤ := measure_ne_top μ univ
  have hkey : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (2 * r) * A ≤ ENNReal.ofReal (r ^ 2) * B + C := by
    intro r hr
    have hpt : ∀ ω, ENNReal.ofReal (2 * r) * f ω ≤ ENNReal.ofReal (r ^ 2) + f ω ^ 2 := by
      intro ω
      by_cases hω : f ω = ⊤
      · rw [hω, sq]
        simp
      · have hle : 2 * r * (f ω).toReal ≤ r ^ 2 + (f ω).toReal ^ 2 := by
          nlinarith [sq_nonneg (r - (f ω).toReal)]
        have hof := ENNReal.ofReal_le_ofReal hle
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hω,
          ENNReal.ofReal_add (sq_nonneg r) (sq_nonneg _),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω] at hof
        exact hof
    calc
      ENNReal.ofReal (2 * r) * A
          = ∫⁻ ω, ENNReal.ofReal (2 * r) * f ω ∂μ :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (r ^ 2) + f ω ^ 2) ∂μ := lintegral_mono hpt
      _ = (∫⁻ _ω, ENNReal.ofReal (r ^ 2) ∂μ) + C := lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (r ^ 2) * B + C := by rw [lintegral_const]
  have hAtop : A ≠ ⊤ := by
    intro hA
    have h1 := hkey 1 zero_le_one
    have h2pos : ENNReal.ofReal (2 * (1 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [hA, ENNReal.mul_top h2pos] at h1
    have hne : ENNReal.ofReal ((1 : ℝ) ^ 2) * B + C ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop, hCtop⟩
    exact hne (top_unique h1)
  have hBpos : 0 < B.toReal := ENNReal.toReal_pos hB0 hBtop
  have hreal : ∀ r : ℝ, 0 ≤ r → 2 * r * A.toReal ≤ r ^ 2 * B.toReal + C.toReal := by
    intro r hr
    have h1 := hkey r hr
    have hne : ENNReal.ofReal (r ^ 2) * B + C ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop, hCtop⟩
    have h2 := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop) hCtop,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)] at h2
    exact h2
  let r : ℝ := A.toReal / B.toReal
  have hr : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg hBpos.le
  have hrB : r * B.toReal = A.toReal := div_mul_cancel₀ _ hBpos.ne'
  have h3 := hreal r hr
  have hsq : A.toReal ^ 2 ≤ B.toReal * C.toReal := by
    rw [← hrB] at h3 ⊢
    have h4 := mul_le_mul_of_nonneg_right h3 hBpos.le
    ring_nf at h4 ⊢
    linarith
  have h5 := ENNReal.ofReal_le_ofReal hsq
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAtop,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBtop,
    ENNReal.ofReal_toReal hCtop] at h5
  exact h5

/-- Cauchy--Schwarz over occupied cells and then over the parameters. If the good points occupy at
most N cells at almost every parameter, the pairs of good points in a common cell have mass at
least the square of the mass of the good points divided by N and the mass of the parameters. -/
theorem quotient_pairs {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : ProbabilityTheory.Kernel Ω X) [ProbabilityTheory.IsFiniteKernel κ]
    (q : Ω → X → ι) (hq : Measurable (Function.uncurry q)) (G : Set (Ω × X)) (hG : MeasurableSet G)
    (N : ℝ) (hN : 0 < N)
    (hc : ∀ᵐ ω ∂μ, {i | ∃ x, (ω,x) ∈ G ∧ q ω x = i}.Finite ∧
      ({i | ∃ x, (ω,x) ∈ G ∧ q ω x = i}.ncard : ℝ) ≤ N) :
    (∫⁻ ω, κ ω {x | (ω,x) ∈ G} ∂μ)^2 ≤ ENNReal.ofReal N * μ univ *
      ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω,p.1) ∈ G ∧ (ω,p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ := by
  have hae : ∀ᵐ ω ∂μ, (κ ω {x | (ω, x) ∈ G}) ^ 2 ≤ ENNReal.ofReal N *
      ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} := by
    filter_upwards [hc] with ω ⟨hfin, hcard⟩
    let F : Finset ι := hfin.toFinset
    let A : ι → Set X := fun i => {x | (ω, x) ∈ G ∧ q ω x = i}
    have hqω : Measurable (q ω) := hq.comp measurable_prodMk_left
    have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
      (measurable_prodMk_left hG).inter (hqω (MeasurableSet.singleton i))
    have hGω : {x | (ω, x) ∈ G} = ⋃ i ∈ F, A i := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, exists_prop, F, hfin.mem_toFinset, A]
      exact ⟨fun hx => ⟨q ω x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hA_disj : Set.PairwiseDisjoint (F : Set ι) A := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr (by intro x hxi hxj; exact hij (hxi.2.symm.trans hxj.2))
    have hsum1 : κ ω {x | (ω, x) ∈ G} = ∑ i ∈ F, κ ω (A i) := by
      rw [hGω, measure_biUnion_finset hA_disj fun i _ => hA_meas i]
    have hprod_eq : {p : X × X | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} =
        ⋃ i ∈ F, A i ×ˢ A i := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, exists_prop, mem_prod, F, hfin.mem_toFinset, A]
      constructor
      · rintro ⟨h1, h2, hq12⟩
        exact ⟨q ω p.1, ⟨p.1, h1, rfl⟩, ⟨h1, rfl⟩, ⟨h2, hq12.symm⟩⟩
      · rintro ⟨i, _, ⟨h1, hq1⟩, ⟨h2, hq2⟩⟩
        exact ⟨h1, h2, hq1.trans hq2.symm⟩
    have hP_disj : Set.PairwiseDisjoint (F : Set ι) (fun i => A i ×ˢ A i) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr (by intro p hpi hpj; exact hij (hpi.1.2.symm.trans hpj.1.2))
    have hsum2 : ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} =
        ∑ i ∈ F, κ ω (A i) ^ 2 := by
      rw [hprod_eq, measure_biUnion_finset hP_disj fun i _ => (hA_meas i).prod (hA_meas i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.prod_prod, sq]
    have hF_le : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal N := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [F]
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
      exact hcard
    have hcs := sq_sum_le_card_mul_sum_sq_ennreal F (fun i => κ ω (A i))
      (fun i _ => measure_ne_top (κ ω) (A i))
    rw [hsum1, hsum2]
    exact hcs.trans (by gcongr)
  have hint : ∫⁻ ω, (κ ω {x | (ω, x) ∈ G}) ^ 2 ∂μ ≤ ENNReal.ofReal N *
      ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ := by
    calc
      ∫⁻ ω, (κ ω {x | (ω, x) ∈ G}) ^ 2 ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal N *
              ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ :=
            lintegral_mono_ae hae
      _ = ENNReal.ofReal N *
            ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    (∫⁻ ω, κ ω {x | (ω, x) ∈ G} ∂μ) ^ 2
        ≤ μ univ * ∫⁻ ω, (κ ω {x | (ω, x) ∈ G}) ^ 2 ∂μ :=
          sq_lintegral_le_univ_mul_lintegral_sq μ _
    _ ≤ μ univ * (ENNReal.ofReal N *
          ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ) := by
          gcongr
    _ = ENNReal.ofReal N * μ univ *
          ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω, p.1) ∈ G ∧ (ω, p.2) ∈ G ∧ q ω p.1 = q ω p.2} ∂μ := by
          rw [← mul_assoc, mul_comm (μ univ)]

private lemma floor_mem_Icc_of_abs_sub_le {a c R : ℝ} (h : |a - c| ≤ R) :
    ⌊a⌋ ∈ Finset.Icc (⌊c⌋ - (⌈R⌉₊ : ℤ)) (⌊c⌋ + (⌈R⌉₊ : ℤ)) := by
  rw [Finset.mem_Icc]
  have hR : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hab : c - (⌈R⌉₊ : ℝ) ≤ a ∧ a ≤ c + (⌈R⌉₊ : ℝ) := by
    rw [abs_le] at h
    constructor <;> linarith
  constructor
  · rw [Int.le_floor]
    push_cast
    have hc : (⌊c⌋ : ℝ) ≤ c := Int.floor_le c
    linarith
  · have hlt : ⌊a⌋ < ⌊c⌋ + (⌈R⌉₊ : ℤ) + 1 := by
      rw [Int.floor_lt]
      push_cast
      have hc : c < (⌊c⌋ : ℝ) + 1 := Int.lt_floor_add_one c
      linarith
    omega

private def cellBox (b m n : ℕ) (R : ℝ) (u : Z b m) : Finset ((Fin b → ℤ) × (Fin m → ℤ)) :=
  (Fintype.piFinset fun j =>
    Finset.Icc (⌊(2 : ℝ) ^ n * u.1 j⌋ - (⌈R⌉₊ : ℤ)) (⌊(2 : ℝ) ^ n * u.1 j⌋ + (⌈R⌉₊ : ℤ))) ×ˢ
  (Fintype.piFinset fun j =>
    Finset.Icc (⌊(2 : ℝ) ^ n * u.2 j⌋ - (⌈R⌉₊ : ℤ)) (⌊(2 : ℝ) ^ n * u.2 j⌋ + (⌈R⌉₊ : ℤ)))

private lemma card_cellBox (b m n : ℕ) (R : ℝ) (u : Z b m) :
    (cellBox b m n R u).card = (2 * ⌈R⌉₊ + 1) ^ (b + m) := by
  have hIcc : ∀ z : ℤ,
      (Finset.Icc (z - (⌈R⌉₊ : ℤ)) (z + (⌈R⌉₊ : ℤ))).card = 2 * ⌈R⌉₊ + 1 := by
    intro z
    rw [Int.card_Icc]
    have h : z + (⌈R⌉₊ : ℤ) + 1 - (z - (⌈R⌉₊ : ℤ)) = ((2 * ⌈R⌉₊ + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h, Int.toNat_natCast]
  simp only [cellBox, Finset.card_product, Fintype.card_piFinset, hIcc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_add]

private lemma spatialCell_mem_cellBox {b m n : ℕ} {R : ℝ} {u z : Z b m}
    (h : dist u z ≤ R * side n) :
    spatialCell n z ∈ cellBox b m n R u := by
  rw [Prod.dist_eq] at h
  have h1 : dist u.1 z.1 ≤ R * side n := (le_max_left _ _).trans h
  have h2 : dist u.2 z.2 ≤ R * side n := (le_max_right _ _).trans h
  have hpow : (2 : ℝ) ^ n * side n = 1 := by
    rw [side, ← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have hcoord : ∀ {d : ℕ} {x y : E d}, dist x y ≤ R * side n → ∀ j : Fin d,
      |(2 : ℝ) ^ n * y j - (2 : ℝ) ^ n * x j| ≤ R := by
    intro d x y hxy j
    have hj : |y j - x j| ≤ dist x y := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      have hle := Finset.single_le_sum (f := fun i : Fin d => ‖(y - x) i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using hle
    have hmul : |(2 : ℝ) ^ n * y j - (2 : ℝ) ^ n * x j| = (2 : ℝ) ^ n * |y j - x j| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [hmul]
    calc
      (2 : ℝ) ^ n * |y j - x j| ≤ (2 : ℝ) ^ n * (R * side n) :=
        mul_le_mul_of_nonneg_left (hj.trans hxy) (by positivity)
      _ = R * ((2 : ℝ) ^ n * side n) := by ring
      _ = R := by rw [hpow, mul_one]
  rw [cellBox, Finset.mem_product]
  exact ⟨Fintype.mem_piFinset.mpr fun j => floor_mem_Icc_of_abs_sub_le (hcoord h1 j),
    Fintype.mem_piFinset.mpr fun j => floor_mem_Icc_of_abs_sub_le (hcoord h2 j)⟩

private lemma sum_lintegral_eq_lintegral_sum {α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Finset α) (f : α → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∑ i ∈ F, ∫⁻ y, f i y ∂μ = ∫⁻ y, ∑ i ∈ F, f i y ∂μ := by
  classical
  refine Finset.induction_on F ?_ ?_
  · simp
  · intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    rw [ih]
    exact (lintegral_add_left (hf a) (fun y => ∑ i ∈ s, f i y)).symm

/-- The cells whose fixed enlargement carries mass at least a are few: at most C M / a, where M
bounds the total mass. -/
theorem tube_cell_count (k m b : ℕ) (hb : b ≤ k) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) (M a : ℝ) (A : Mat k m) (U : Ortho k) (n : ℕ),
      0 ≤ M → 0 < a → μ univ ≤ ENNReal.ofReal M →
      {i | ∃ x, spatialCell n (proj hb A U x) = i ∧ ENNReal.ofReal a ≤
        μ {y | dist (proj hb A U y) (proj hb A U x) ≤ R*side n}}.Finite ∧
      ({i | ∃ x, spatialCell n (proj hb A U x) = i ∧ ENNReal.ofReal a ≤
        μ {y | dist (proj hb A U y) (proj hb A U x) ≤ R*side n}}.ncard : ℝ) ≤ C*M/a := by
  classical
  let C₀ : ℕ := (2 * ⌈R⌉₊ + 1) ^ (b + m)
  refine ⟨(C₀ : ℝ), Nat.cast_pos.mpr (pow_pos (Nat.succ_pos _) _), ?_⟩
  intro μ M a A U n hM ha hμ
  let T : Z k m → Z b m := proj hb A U
  let I : Set ((Fin b → ℤ) × (Fin m → ℤ)) :=
    {i | ∃ x, spatialCell n (T x) = i ∧
      ENNReal.ofReal a ≤ μ {y | dist (T y) (T x) ≤ R * side n}}
  let xOf : (Fin b → ℤ) × (Fin m → ℤ) → Z k m := fun i =>
    if hi : i ∈ I then hi.choose else 0
  let D : (Fin b → ℤ) × (Fin m → ℤ) → Set (Z k m) := fun i =>
    {y | dist (T y) (T (xOf i)) ≤ R * side n}
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i =>
    (isClosed_Iic.preimage ((continuous_proj hb A U).dist continuous_const)).measurableSet
  have hbound : ∀ F : Finset ((Fin b → ℤ) × (Fin m → ℤ)),
      (F : Set ((Fin b → ℤ) × (Fin m → ℤ))) ⊆ I → (F.card : ℝ) ≤ (C₀ : ℝ) * M / a := by
    intro F hF
    have hcard_le : (F.card : ℝ≥0∞) * ENNReal.ofReal a ≤ (C₀ : ℝ≥0∞) * ENNReal.ofReal M := by
      calc
        (F.card : ℝ≥0∞) * ENNReal.ofReal a
            = ∑ _i ∈ F, ENNReal.ofReal a := by simp
        _ ≤ ∑ i ∈ F, μ (D i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hI : i ∈ I := hF hi
              have hx : xOf i = hI.choose := dif_pos hI
              dsimp only [D]
              rw [hx]
              exact hI.choose_spec.2
        _ = ∑ i ∈ F, ∫⁻ y, (D i).indicator (1 : Z k m → ℝ≥0∞) y ∂μ := by
              refine Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hD_meas i)).symm
        _ = ∫⁻ y, ∑ i ∈ F, (D i).indicator (1 : Z k m → ℝ≥0∞) y ∂μ :=
              sum_lintegral_eq_lintegral_sum μ F
                (fun i => (D i).indicator (1 : Z k m → ℝ≥0∞))
                (fun i => measurable_const.indicator (hD_meas i))
        _ ≤ ∫⁻ _y, (C₀ : ℝ≥0∞) ∂μ := by
              refine lintegral_mono fun y => ?_
              have hsub : F.filter (fun i => y ∈ D i) ⊆ cellBox b m n R (T y) := by
                intro i hi
                rw [Finset.mem_filter] at hi
                have hI : i ∈ I := hF hi.1
                have hx : xOf i = hI.choose := dif_pos hI
                have hcell : spatialCell n (T (xOf i)) = i := by
                  rw [hx]
                  exact hI.choose_spec.1
                rw [← hcell]
                exact spatialCell_mem_cellBox hi.2
              have hsum_ind : ∑ i ∈ F, (D i).indicator (1 : Z k m → ℝ≥0∞) y =
                  ((F.filter (fun i => y ∈ D i)).card : ℝ≥0∞) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hy : y ∈ D i <;> simp [Set.indicator, hy]
              rw [hsum_ind]
              exact Nat.cast_le.mpr
                ((Finset.card_le_card hsub).trans_eq (card_cellBox b m n R (T y)))
        _ = (C₀ : ℝ≥0∞) * μ univ := lintegral_const _
        _ ≤ (C₀ : ℝ≥0∞) * ENNReal.ofReal M := by gcongr
    rw [← ENNReal.ofReal_natCast F.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card),
      ← ENNReal.ofReal_natCast C₀, ← ENNReal.ofReal_mul (Nat.cast_nonneg C₀)] at hcard_le
    have hmul : (F.card : ℝ) * a ≤ (C₀ : ℝ) * M :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg C₀) hM)).mp hcard_le
    exact (le_div_iff₀ ha).mpr hmul
  have hI_fin : I.Finite := by
    by_contra hinf
    obtain ⟨F, hFI, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(C₀ : ℝ) * M / a⌋₊ + 1)
    have h1 : (F.card : ℝ) ≤ (C₀ : ℝ) * M / a := hbound F hFI
    have h2 : (C₀ : ℝ) * M / a < ((⌊(C₀ : ℝ) * M / a⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one ((C₀ : ℝ) * M / a)
    rw [hFcard] at h1
    linarith
  refine ⟨hI_fin, ?_⟩
  have hle := hbound hI_fin.toFinset hI_fin.coe_toFinset.subset
  rwa [← Set.ncard_coe_finset hI_fin.toFinset, hI_fin.coe_toFinset] at hle

end NullSections
