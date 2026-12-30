-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gaussian

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane
variable {k m : ℕ}

/-! ### Covering closed balls by smaller balls -/

private lemma norm_le_of_coord_le {n : ℕ} {v : E n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i : Fin n, |v i| ≤ δ) : ‖v‖ ≤ ((n : ℝ) + 1) * δ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖v i‖ ≤ δ := by simpa [Real.norm_eq_abs] using hv i
          nlinarith [norm_nonneg (v i)]
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg δ)
  calc √(∑ i : Fin n, ‖v i‖ ^ 2)
      ≤ √(((n : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_le_sqrt h1
    _ = √((((n : ℝ) + 1) * δ) ^ 2) := by ring_nf
    _ = ((n : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)

private lemma cover_E (n : ℕ) (x : E n) {r : ℝ} (hr : 0 < r) (L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset (E n),
      (s.card : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ n * (L : ℝ) ^ n ∧
      Metric.closedBall x ((L : ℝ) * r) ⊆ ⋃ y ∈ s, Metric.closedBall y r := by
  classical
  let δ : ℝ := r / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let N : ℕ := L * (n + 1)
  let grid : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
  let center : (Fin n → ℤ) → E n := fun q ↦ x + WithLp.toLp 2 (fun i ↦ (q i : ℝ) * δ)
  refine ⟨grid.image center, ?_, ?_⟩
  · have hcard : (grid.image center).card ≤ grid.card := Finset.card_image_le
    have hgrid : grid.card = (2 * N + 1) ^ n := by
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      have hIcc : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
      rw [hIcc, Int.toNat_natCast]
    have hbd : 2 * N + 1 ≤ (2 * (n + 1) + 1) * L := by
      dsimp [N]
      nlinarith
    have hpow : (2 * N + 1) ^ n ≤ ((2 * (n + 1) + 1) * L) ^ n := Nat.pow_le_pow_left hbd n
    have hle : (grid.image center).card ≤ (2 * (n + 1) + 1) ^ n * L ^ n := by
      calc (grid.image center).card
          ≤ grid.card := hcard
        _ = (2 * N + 1) ^ n := hgrid
        _ ≤ ((2 * (n + 1) + 1) * L) ^ n := hpow
        _ = (2 * (n + 1) + 1) ^ n * L ^ n := Nat.mul_pow _ _ _
    exact_mod_cast hle
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    let q : Fin n → ℤ := fun i ↦ ⌊(y i - x i) / δ⌋
    have hq : q ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hcoord : |y i - x i| ≤ (L : ℝ) * r := by
        have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans hy
      have hdiv : |(y i - x i) / δ| ≤ (N : ℝ) := by
        rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        have hN : (N : ℝ) * δ = (L : ℝ) * r := by
          dsimp [N, δ]
          push_cast
          field_simp
        linarith
      rw [abs_le] at hdiv
      constructor
      · exact Int.le_floor.mpr (by exact_mod_cast hdiv.1)
      · exact_mod_cast (Int.floor_le ((y i - x i) / δ)).trans hdiv.2
    refine Set.mem_iUnion₂.mpr ⟨center q, Finset.mem_image_of_mem center hq, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hstep : ‖y - center q‖ ≤ ((n : ℝ) + 1) * δ := by
      apply norm_le_of_coord_le hδ.le
      intro i
      have h1 : (y - center q) i = ((y i - x i) / δ - (q i : ℝ)) * δ := by
        have h2 : (center q) i = x i + (q i : ℝ) * δ := by simp [center]
        rw [PiLp.sub_apply, h2]
        field_simp [hδ.ne']
        ring
      rw [h1, abs_mul, abs_of_pos hδ]
      have hfl1 : 0 ≤ (y i - x i) / δ - (q i : ℝ) :=
        sub_nonneg.mpr (Int.floor_le _)
      have hfl2 : (y i - x i) / δ - (q i : ℝ) ≤ 1 := by
        linarith [Int.lt_floor_add_one ((y i - x i) / δ)]
      rw [abs_of_nonneg hfl1]
      nlinarith
    have hmul : ((n : ℝ) + 1) * δ = r := by
      dsimp [δ]; field_simp
    linarith

lemma cover_Z (k m : ℕ) (z : Z k m) {r : ℝ} (hr : 0 < r) (L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset (Z k m),
      (s.card : ℝ) ≤ (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) *
        (L : ℝ) ^ (k + m) ∧
      Metric.closedBall z ((L : ℝ) * r) ⊆ ⋃ w ∈ s, Metric.closedBall w r := by
  obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := cover_E k z.1 hr L hL
  obtain ⟨s₂, hs₂_card, hs₂_cov⟩ := cover_E m z.2 hr L hL
  refine ⟨s₁ ×ˢ s₂, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul]
    calc (s₁.card : ℝ) * (s₂.card : ℝ)
        ≤ (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * (L : ℝ) ^ k) *
            (((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m * (L : ℝ) ^ m) :=
          mul_le_mul hs₁_card hs₂_card (Nat.cast_nonneg _) (by positivity)
      _ = (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) *
            (L : ℝ) ^ (k + m) := by rw [pow_add]; ring
  · intro w hw
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hw
    obtain ⟨u, hu, hwu⟩ := Set.mem_iUnion₂.mp (hs₁_cov hw.1)
    obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.mp (hs₂_cov hw.2)
    refine Set.mem_iUnion₂.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨hwu, hwv⟩

/-! ### Shell summation for Gaussian energies -/

private lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  by_cases hf : Integrable f ν
  · rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)]
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

noncomputable def shellConst (c : ℝ) (D : ℕ) : ℝ :=
  Real.exp (c / 2) / (c / (2 * ((D : ℝ) + 1))) ^ D * (1 - Real.exp (-(c / 2)))⁻¹

lemma shellConst_nonneg {c : ℝ} (hc : 0 < c) (D : ℕ) : 0 ≤ shellConst c D := by
  unfold shellConst
  have hq : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : 0 < 1 - Real.exp (-(c / 2)) := sub_pos.mpr hq
  positivity

private lemma shell_lintegral_le {X : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) {c t C₀ B : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (D : ℕ) (x : X)
    (hball : ∀ L : ℕ, ν (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)) ≤
      ENNReal.ofReal (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν ≤
      ENNReal.ofReal (shellConst c D * C₀ * B) := by
  let α : ℝ := c / (2 * ((D : ℝ) + 1))
  have hα : 0 < α := div_pos hc (by positivity)
  let K : ℝ := Real.exp (c / 2) / α ^ D
  have hK : 0 ≤ K := by positivity
  let q : ℝ := Real.exp (-(c / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_bd : ∀ L : ℕ,
      Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D ≤ K * q ^ L := by
    intro L
    have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      rcases L with _ | L
      · simp
      · push_cast; nlinarith
    have h1 : Real.exp (-c * (L : ℝ) ^ 2) ≤ Real.exp (-c * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : α * ((L + 1 : ℕ) : ℝ) ≤ Real.exp (α * ((L + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (α * ((L + 1 : ℕ) : ℝ))]
    have h3 : α ^ D * ((L + 1 : ℕ) : ℝ) ^ D ≤
        Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) := by
      calc α ^ D * ((L + 1 : ℕ) : ℝ) ^ D
          = (α * ((L + 1 : ℕ) : ℝ)) ^ D := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (α * ((L + 1 : ℕ) : ℝ))) ^ D :=
            pow_le_pow_left₀ (by positivity) h2 D
        _ = Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) := (Real.exp_natCast_mul D _).symm
    have hDα : (D : ℝ) * α ≤ c / 2 := by
      dsimp [α]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : (D : ℝ) * (α * ((L + 1 : ℕ) : ℝ)) ≤ c / 2 + (c / 2) * (L : ℝ) := by
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hL0 : 0 ≤ (L : ℝ) + 1 := by positivity
      have hmul : (D : ℝ) * α * ((L : ℝ) + 1) ≤ (c / 2) * ((L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hDα hL0
      linarith
    have h5 : Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) ≤
        Real.exp (c / 2) * Real.exp ((c / 2) * (L : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr h4
    have h6 : Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) ≤
        Real.exp (c / 2) * q ^ L := by
      calc Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D)
          ≤ Real.exp (-c * (L : ℝ)) * (Real.exp (c / 2) * Real.exp ((c / 2) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (h3.trans h5) (Real.exp_pos _).le
        _ = Real.exp (c / 2) * (Real.exp (-c * (L : ℝ)) * Real.exp ((c / 2) * (L : ℝ))) := by
            ring
        _ = Real.exp (c / 2) * Real.exp ((L : ℝ) * (-(c / 2))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = Real.exp (c / 2) * q ^ L := by
            rw [Real.exp_natCast_mul]
    have h7 : α ^ D * (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D) ≤
        Real.exp (c / 2) * q ^ L := by
      calc α ^ D * (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D)
          = Real.exp (-c * (L : ℝ) ^ 2) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) := by ring
        _ ≤ Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Real.exp (c / 2) * q ^ L := h6
    have hαD : 0 < α ^ D := pow_pos hα D
    rw [show K * q ^ L = Real.exp (c / 2) * q ^ L / α ^ D by dsimp [K]; ring]
    exact (le_div_iff₀ hαD).mpr (by linarith)
  have hpt : ∀ y : X, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ≤
      ∑' L : ℕ, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y := by
    intro y
    let L : ℕ := ⌊‖x - y‖ / t⌋₊
    have hy : y ∈ Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have hlt : ‖x - y‖ / t < (L : ℝ) + 1 := Nat.lt_floor_add_one (‖x - y‖ / t)
      have hmul : ‖x - y‖ < ((L : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hlt
      push_cast
      linarith
    have hle_exp : -c * ‖x - y‖ ^ 2 / t ^ 2 ≤ -c * (L : ℝ) ^ 2 := by
      have hfl : (L : ℝ) ≤ ‖x - y‖ / t := Nat.floor_le (div_nonneg (norm_nonneg _) ht.le)
      have hsq : (L : ℝ) ^ 2 ≤ (‖x - y‖ / t) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hfl 2
      rw [div_pow] at hsq
      have hmul : -c * (‖x - y‖ ^ 2 / t ^ 2) ≤ -c * (L : ℝ) ^ 2 := by nlinarith
      linarith [mul_div_assoc (-c) (‖x - y‖ ^ 2) (t ^ 2)]
    calc ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2))
        ≤ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle_exp)
      _ = (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y := by
          rw [Set.indicator_of_mem hy]
      _ ≤ ∑' M : ℕ, (Metric.closedBall x (((M + 1 : ℕ) : ℝ) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (M : ℝ) ^ 2))) y := by
          let g : ℕ → ℝ≥0∞ := fun M ↦
            (Metric.closedBall x (((M + 1 : ℕ) : ℝ) * t)).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (M : ℝ) ^ 2))) y
          change g L ≤ ∑' M : ℕ, g M
          exact le_tsum g L
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν
      ≤ ∫⁻ y, ∑' L : ℕ, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y ∂ν :=
        lintegral_mono hpt
    _ = ∑' L : ℕ, ∫⁻ y, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y ∂ν :=
        lintegral_tsum fun L ↦
          (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
    _ = ∑' L : ℕ, ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) *
          ν (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)) := by
        congr 1; ext L
        rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    _ ≤ ∑' L : ℕ, ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) *
          ENNReal.ofReal (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B) :=
        tsum_le_tsum fun L ↦ mul_le_mul' le_rfl (hball L)
    _ ≤ ∑' L : ℕ, ENNReal.ofReal (K * C₀ * B) * (ENNReal.ofReal q) ^ L := by
        apply tsum_le_tsum
        intro L
        dsimp only
        rw [← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * C₀ * B)]
        apply ENNReal.ofReal_le_ofReal
        have hKL := hexp_bd L
        have hCB : 0 ≤ C₀ * B := mul_nonneg hC₀ hB
        calc Real.exp (-c * (L : ℝ) ^ 2) * (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B)
            = (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D) * (C₀ * B) := by ring
          _ ≤ (K * q ^ L) * (C₀ * B) := mul_le_mul_of_nonneg_right hKL hCB
          _ = K * C₀ * B * q ^ L := by ring
    _ = ENNReal.ofReal (K * C₀ * B) * ∑' L : ℕ, (ENNReal.ofReal q) ^ L :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (K * C₀ * B) * (1 - ENNReal.ofReal q)⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (shellConst c D * C₀ * B) := by
        have hsub : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le]
        rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [shellConst, K, α, q]
        ring

lemma gZ_le_of_ball {c t W B : ℝ} (hc : 0 < c) (ht : 0 < t) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (μ : Measure (Z k m)) (hμ_univ : μ univ ≤ ENNReal.ofReal W)
    (hball : ∀ z : Z k m, μ (Metric.closedBall z t) ≤ ENNReal.ofReal B) :
    gZ c t μ ≤
      (shellConst c (k + m) *
        (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) * W) * B := by
  let C_Z : ℝ := ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m
  have hC_Z : 0 ≤ C_Z := by positivity
  have hshell_ball : ∀ z : Z k m, ∀ L : ℕ,
      μ (Metric.closedBall z (((L + 1 : ℕ) : ℝ) * t)) ≤
        ENNReal.ofReal (C_Z * ((L + 1 : ℕ) : ℝ) ^ (k + m) * B) := by
    intro z L
    obtain ⟨s, hs_card, hs_cov⟩ := cover_Z k m z ht (L + 1) (Nat.succ_pos L)
    calc μ (Metric.closedBall z (((L + 1 : ℕ) : ℝ) * t))
        ≤ μ (⋃ w ∈ s, Metric.closedBall w t) := measure_mono hs_cov
      _ ≤ ∑ w ∈ s, μ (Metric.closedBall w t) := measure_biUnion_finset_le s _
      _ ≤ ∑ _w ∈ s, ENNReal.ofReal B := Finset.sum_le_sum fun w _ ↦ hball w
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((s.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_Z * ((L + 1 : ℕ) : ℝ) ^ (k + m) * B) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs_card hB)
  have h_enn : ENNReal.ofReal (gZ c t μ) ≤
      ENNReal.ofReal ((shellConst c (k + m) * C_Z * W) * B) := by
    calc ENNReal.ofReal (gZ c t μ)
        ≤ ∫⁻ z, ENNReal.ofReal (∫ w, Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ∂μ) ∂μ :=
          ofReal_integral_le_lintegral μ _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ :=
          lintegral_mono fun z ↦ ofReal_integral_le_lintegral μ _ (fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ _z, ENNReal.ofReal (shellConst c (k + m) * C_Z * B) ∂μ :=
          lintegral_mono fun z ↦ shell_lintegral_le μ hc ht hC_Z hB (k + m) z (hshell_ball z)
      _ = ENNReal.ofReal (shellConst c (k + m) * C_Z * B) * μ univ := lintegral_const _
      _ ≤ ENNReal.ofReal (shellConst c (k + m) * C_Z * B) * ENNReal.ofReal W :=
          mul_le_mul' le_rfl hμ_univ
      _ = ENNReal.ofReal ((shellConst c (k + m) * C_Z * W) * B) := by
          have hsc : 0 ≤ shellConst c (k + m) := shellConst_nonneg hc (k + m)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsc : 0 ≤ shellConst c (k + m) := shellConst_nonneg hc (k + m)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

lemma gE_le_of_ball {t W B : ℝ} (ht : 0 < t) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (ν : Measure (E m)) (hν_univ : ν univ ≤ ENNReal.ofReal W)
    (hball : ∀ p : E m, ν (Metric.closedBall p t) ≤ ENNReal.ofReal B) :
    gE t ν ν ≤ (shellConst (1 / 2) m * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m * W) * B := by
  let C_E : ℝ := ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m
  have hC_E : 0 ≤ C_E := by positivity
  have hshell_ball : ∀ p : E m, ∀ L : ℕ,
      ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t)) ≤
        ENNReal.ofReal (C_E * ((L + 1 : ℕ) : ℝ) ^ m * B) := by
    intro p L
    obtain ⟨s, hs_card, hs_cov⟩ := cover_E m p ht (L + 1) (Nat.succ_pos L)
    calc ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t))
        ≤ ν (⋃ q ∈ s, Metric.closedBall q t) := measure_mono hs_cov
      _ ≤ ∑ q ∈ s, ν (Metric.closedBall q t) := measure_biUnion_finset_le s _
      _ ≤ ∑ _q ∈ s, ENNReal.ofReal B := Finset.sum_le_sum fun q _ ↦ hball q
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((s.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_E * ((L + 1 : ℕ) : ℝ) ^ m * B) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs_card hB)
  have h_enn : ENNReal.ofReal (gE t ν ν) ≤
      ENNReal.ofReal ((shellConst (1 / 2) m * C_E * W) * B) := by
    calc ENNReal.ofReal (gE t ν ν)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν :=
          ofReal_integral_le_lintegral ν _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂ν ∂ν :=
          lintegral_mono fun x ↦ ofReal_integral_le_lintegral ν _ (fun _ ↦ (Real.exp_pos _).le)
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2) * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν ∂ν := by
          congr 1; ext x; congr 1; ext y; congr 2; ring
      _ ≤ ∫⁻ _x, ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) ∂ν :=
          lintegral_mono fun x ↦
            shell_lintegral_le ν (by norm_num : (0 : ℝ) < 1 / 2) ht hC_E hB m x (hshell_ball x)
      _ = ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) * ν univ := lintegral_const _
      _ ≤ ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) * ENNReal.ofReal W :=
          mul_le_mul' le_rfl hν_univ
      _ = ENNReal.ofReal ((shellConst (1 / 2) m * C_E * W) * B) := by
          have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

lemma SE_nonneg (M : ℕ) (t : ℝ) (α : Measure (E m)) : 0 ≤ SE M t α :=
  integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _)) (Real.exp_pos _).le

private lemma gE_nonneg (t : ℝ) (α β : Measure (E m)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le

lemma J_nonneg {t : ℝ} (ht : 0 < t) (α β : Measure (E m)) : 0 ≤ J t α β :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (gE_nonneg t α β)

lemma gE_le_mul_univ (t : ℝ) (α β : Measure (E m)) {W : ℝ} (hW : 0 ≤ W)
    (hα : α univ ≤ ENNReal.ofReal W) (hβ : β univ ≤ ENNReal.ofReal W) :
    gE t α β ≤ W ^ 2 := by
  have h1 : ENNReal.ofReal (gE t α β) ≤ ENNReal.ofReal (W ^ 2) := by
    calc ENNReal.ofReal (gE t α β)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) ∂α :=
          ofReal_integral_le_lintegral α _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂β ∂α :=
          lintegral_mono fun x ↦ ofReal_integral_le_lintegral β _ (fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ _x, ∫⁻ _y, (1 : ℝ≥0∞) ∂β ∂α :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      _ = β univ * α univ := by simp [lintegral_const]
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal W := mul_le_mul' hβ hα
      _ = ENNReal.ofReal (W ^ 2) := by rw [← ENNReal.ofReal_mul hW, sq]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg W)).mp h1


end KPlane
