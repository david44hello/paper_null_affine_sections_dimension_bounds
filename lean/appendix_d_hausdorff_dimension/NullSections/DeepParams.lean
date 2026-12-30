-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SingTransfer
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Depths and costs for the positive pairing in (2.7)

The moment loss and the averaging radius determine the fine-band exponent.
Choose the split depth G first, then the record depth L. Both depths are
multipliers of the mollifier depth J and are independent of J.
-/

variable {m q : ℕ} {s z θ : ℝ}

theorem deep_alpha_pos (hθq : θ < q) (hz : 2 * (m : ℝ) + q < z) :
    0 < (z - θ) / 2 - m := by
  linarith

/-- Simultaneous parameters for the singular moment, the split into two
frequency ranges and the matched square bound. -/
structure DeepParams (m q : ℕ) (s z θ : ℝ) where
  lam : ℝ
  ε : ℝ
  G : ℕ
  L : ℕ
  alpha_pos : 0 < (z - θ) / 2 - m
  lam_pos : 0 < lam
  eps_pos : 0 < ε
  gap : 0 < s - ((m : ℝ) + 1) - ε - (1 + lam) * θ
  two_lt_G : 2 < G
  G_lt_L : G < L
  fine : (m : ℝ) + 6 < G * singularKappa s (m + 1) ε lam θ
  match_gap : (G : ℝ) * (z - (m + (q : ℝ))) < L * (s - (m + (q : ℝ)))
  dim_lt_s : (m : ℝ) + q < s
  dim_add_m_lt_z : (m : ℝ) + q + m < z

/-- The exponent supplied by the singular transfer for this choice. -/
def DeepParams.kappa (P : DeepParams m q s z θ) : ℝ :=
  singularKappa s (m + 1) P.ε P.lam θ

theorem DeepParams.kappa_pos (P : DeepParams m q s z θ) : 0 < P.kappa :=
  singularKappa_pos (by positivity) P.lam_pos P.gap

/-- Only the displayed dimension and loss inequalities enter the choice.
In particular the same construction includes zero loss. -/
theorem exists_deepParams (hs : (m : ℝ) + q < s) (hθ : 0 ≤ θ)
    (hθq : θ < q) (hθs : θ < s - m - 1) (hz : 2 * (m : ℝ) + q < z) :
    Nonempty (DeepParams m q s z θ) := by
  let p := (m : ℝ) + 1
  let d := (m : ℝ) + q
  have hp : 0 < p := by unfold p; positivity
  have hsd : 0 < s - d := sub_pos.mpr hs
  have ht : 0 < θ + 1 := by linarith
  obtain ⟨lam, hlam, hsmall⟩ := exists_between
    (div_pos (show 0 < s - p - θ by unfold p; linarith) ht)
  -- The same small value works for both losses, including when θ = 0.
  have hgap : 0 < s - p - lam - (1 + lam) * θ := by
    linarith [(lt_div_iff₀ ht).mp hsmall]
  let κ := singularKappa s p lam lam θ
  have hκ : 0 < κ := singularKappa_pos hp hlam hgap
  obtain ⟨G, hG⟩ := exists_nat_gt (max 2 (((m : ℝ) + 6) / κ))
  obtain ⟨hG₂, hfine⟩ := max_lt_iff.mp hG
  obtain ⟨L, hL⟩ := exists_nat_gt (max (G : ℝ) (G * (z - d) / (s - d)))
  obtain ⟨hGL, hmatch⟩ := max_lt_iff.mp hL
  exact ⟨⟨lam, lam, G, L, deep_alpha_pos hθq hz, hlam, hlam, hgap,
    by exact_mod_cast hG₂, by exact_mod_cast hGL, (div_lt_iff₀ hκ).mp hfine,
    (div_lt_iff₀ hsd).mp hmatch, hs, by linarith⟩⟩

private theorem deep_side_mul (J D : ℕ) : side (J * D) = side J ^ (D : ℝ) := by
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow, Real.rpow_natCast, pow_mul]

/-- At every scale above the split, the all-scale tail at the end of the
record satisfies the matching inequality of the cap estimate. -/
theorem deep_cutoff_le {d t : ℝ} {G L : ℕ} (hz : d ≤ z)
    (hmatch : (G : ℝ) * (z - d) ≤ L * (s - d)) (J : ℕ) (ht : side (J * G) ≤ t) :
    side (J * L) ^ (s - d) ≤ t ^ (z - d) := by
  refine le_trans ?_ (Real.rpow_le_rpow (side_pos _).le ht (sub_nonneg.mpr hz))
  rw [deep_side_mul, deep_side_mul, ← Real.rpow_mul (side_pos J).le,
    ← Real.rpow_mul (side_pos J).le]
  exact Real.rpow_le_rpow_of_exponent_ge (side_pos J) (side_le_one J) hmatch

theorem DeepParams.cutoff_le (P : DeepParams m q s z θ) (J : ℕ) {t : ℝ}
    (ht : side (J * P.G) ≤ t) :
    side (J * P.L) ^ (s - (m + (q : ℝ))) ≤ t ^ (z - (m + (q : ℝ))) :=
  deep_cutoff_le (by linarith [P.dim_add_m_lt_z, Nat.cast_nonneg (α := ℝ) m])
    P.match_gap.le J ht

/-- Both depth hypotheses of the matched square estimate, in record order. -/
theorem DeepParams.cap_match (P : DeepParams m q s z θ) {J i : ℕ} (hi : i ≤ P.G * J) :
    i ≤ P.L * J ∧
      side (P.L * J) ^ (s - (m + (q : ℝ))) ≤ side i ^ (z - (m + (q : ℝ))) := by
  refine ⟨hi.trans (Nat.mul_le_mul_right J P.G_lt_L.le), ?_⟩
  rw [Nat.mul_comm P.L]
  apply P.cutoff_le
  rw [Nat.mul_comm J]
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi

/-! ### Summing the three costs -/

variable {α c κ : ℝ} {G : ℕ}

private theorem deep_geometric {a : ℝ} (ha : 0 < a) :
    HasSum (fun i : ℕ ↦ side i ^ a) (1 - (2⁻¹ : ℝ) ^ a)⁻¹ := by
  have hr : 0 ≤ (2⁻¹ : ℝ) := by norm_num
  simpa only [side, zpow_neg, zpow_natCast, ← inv_pow, Real.rpow_pow_comm hr] using
    hasSum_geometric_of_lt_one (Real.rpow_nonneg hr a) (Real.rpow_lt_one hr (by norm_num) ha)

private theorem deep_geometric_pos {a : ℝ} (ha : 0 < a) :
    0 < (1 - (2⁻¹ : ℝ) ^ a)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))

/-- Interpolate between the bounded multiplier and its quadratic gain. -/
theorem deep_multiplier_le {x : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (hc₂ : c ≤ 2) :
    min 1 (x ^ 2) ≤ x ^ c := by
  rcases le_total x 1 with hx₁ | hx₁
  · refine (min_le_right _ _).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx₁ hc₂
  · exact (min_le_left _ _).trans (Real.one_le_rpow hx₁ hc)

/-- The middle bands, including the low ball at depth zero. The constant is
independent even of the number of terms. -/
theorem deep_middle_sum_le (hc : 0 ≤ c) (hcα : c < α) (hc₂ : c ≤ 2) (J N : ℕ) :
    (∑ i ∈ Finset.range N, min 1 ((side J / side i) ^ 2) * side i ^ α) ≤
      side J ^ c * (1 - (2⁻¹ : ℝ) ^ (α - c))⁻¹ := by
  have hJ := side_pos J
  refine le_trans (b := ∑ i ∈ Finset.range N, side J ^ c * side i ^ (α - c)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    have hi := side_pos i
    refine (mul_le_mul_of_nonneg_right (deep_multiplier_le (div_pos hJ hi) hc hc₂)
      (Real.rpow_nonneg hi.le α)).trans_eq ?_
    rw [Real.div_rpow hJ.le hi.le, Real.rpow_sub hi]
    ring
  · exact sum_le_hasSum _ (fun i _ ↦ mul_nonneg (Real.rpow_nonneg hJ.le _)
      (Real.rpow_nonneg (side_pos i).le _))
      ((deep_geometric (sub_pos.mpr hcα)).mul_left (side J ^ c))

/-- Exact geometric tail, starting with the band at the split. -/
theorem deep_tail_hasSum (hκ : 0 < κ) (G J : ℕ) :
    HasSum (fun i : ℕ ↦ side (G * J + i) ^ κ)
      (side J ^ ((G : ℝ) * κ) * (1 - (2⁻¹ : ℝ) ^ κ)⁻¹) := by
  have hside (i : ℕ) : side (G * J + i) = side (G * J) * side i := by
    simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
    rw [pow_add]
  have hscale : side (G * J) ^ κ = side J ^ ((G : ℝ) * κ) := by
    rw [Nat.mul_comm, deep_side_mul, ← Real.rpow_mul (side_pos J).le]
  simp only [hside, Real.mul_rpow (side_pos _).le (side_pos _).le, hscale]
  exact (deep_geometric hκ).mul_left _

/-- This height is admissible in the singular first-moment bound. -/
theorem one_le_deep_height (m J : ℕ) : 1 ≤ side J ^ (-(m : ℝ) - 3) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (side_pos J) (side_le_one J)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- After multiplication by the height, the fine tail costs at most a cubic power. -/
theorem deep_fine_le (hκ : 0 < κ) (hG : (m : ℝ) + 6 < G * κ) (J : ℕ) :
    side J ^ (-(m : ℝ) - 3) * (∑' i : ℕ, side (G * J + i) ^ κ) ≤
      side J ^ (3 : ℝ) * (1 - (2⁻¹ : ℝ) ^ κ)⁻¹ := by
  rw [(deep_tail_hasSum hκ G J).tsum_eq, ← mul_assoc, ← Real.rpow_add (side_pos J)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (side_pos J) (side_le_one J) (by linarith))
    (deep_geometric_pos hκ).le

/-- Restoring the discarded mass costs exactly a cubic power. -/
theorem deep_restore_eq (m J : ℕ) :
    side J ^ (-(m : ℝ)) / side J ^ (-(m : ℝ) - 3) = side J ^ (3 : ℝ) := by
  rw [← Real.rpow_sub (side_pos J)]
  congr 1
  ring

/-- Geometric cost of the positive pairing. The finite range stops just
before the split, so the reindexed tail includes the splitting band once. -/
def deepCost (m : ℕ) (α κ : ℝ) (G J : ℕ) : ℝ :=
  let ℓ := side J
  let M := ℓ ^ (-(m : ℝ) - 3)
  (∑ i ∈ Finset.range (G * J), min 1 ((ℓ / side i) ^ 2) * side i ^ α) +
    M * (∑' i : ℕ, side (G * J + i) ^ κ) + ℓ ^ (-(m : ℝ)) / M

/-- Uniform power bound with the same G and κ for every admissible c. -/
theorem deep_cost_bound (hκ : 0 < κ) (hG : (m : ℝ) + 6 < G * κ)
    (hc : 0 < c) (hcα : c < α) (hc₂ : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, deepCost m α κ G J ≤ C * side J ^ c := by
  let A := (1 - (2⁻¹ : ℝ) ^ (α - c))⁻¹
  let B := (1 - (2⁻¹ : ℝ) ^ κ)⁻¹
  have hA : 0 < A := deep_geometric_pos (sub_pos.mpr hcα)
  have hB : 0 < B := deep_geometric_pos hκ
  refine ⟨A + B + 1, by positivity, fun J ↦ ?_⟩
  have h₃ : side J ^ (3 : ℝ) ≤ side J ^ c :=
    Real.rpow_le_rpow_of_exponent_ge (side_pos J) (side_le_one J) (by linarith)
  have hmid := deep_middle_sum_le hc.le hcα hc₂.le J (G * J)
  have hfine := (deep_fine_le hκ hG J).trans (mul_le_mul_of_nonneg_right h₃ hB.le)
  have hrest := (deep_restore_eq m J).le.trans h₃
  calc
    deepCost m α κ G J ≤ side J ^ c * A + side J ^ c * B + side J ^ c :=
      add_le_add (add_le_add hmid hfine) hrest
    _ = (A + B + 1) * side J ^ c := by ring

theorem DeepParams.cost_bound (P : DeepParams m q s z θ)
    (hc : 0 < c) (hcα : c < (z - θ) / 2 - m) (hc₂ : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ J, deepCost m ((z - θ) / 2 - m) P.kappa P.G J ≤ C * side J ^ c :=
  deep_cost_bound P.kappa_pos P.fine hc hcα hc₂

/-- Leave a little slack in the exponent to absorb any fixed constant in
the positive pairing estimate, retaining the desired power c in (2.7). -/
theorem DeepParams.eventually_cost_le (P : DeepParams m q s z θ)
    (hc : 0 < c) (hcα : c < (z - θ) / 2 - m) (hc₂ : c < 2) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ J in atTop, K * deepCost m ((z - θ) / 2 - m) P.kappa P.G J ≤ side J ^ c := by
  obtain ⟨b, hcb, hb⟩ := exists_between (lt_min hcα hc₂)
  obtain ⟨hbα, hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨C, _, hC⟩ := P.cost_bound (hc.trans hcb) hbα hb₂
  filter_upwards [absorb_constant (C := K * C) hcb] with J hJ
  refine (mul_le_mul_of_nonneg_left (hC J) hK).trans ?_
  rwa [← mul_assoc]

/-- Choose all the deep parameters, a positive exponent and a uniform
constant together, before the mollifier depth is specified. -/
theorem exists_deep_estimates (hs : (m : ℝ) + q < s) (hθ : 0 ≤ θ)
    (hθq : θ < q) (hθs : θ < s - m - 1) (hz : 2 * (m : ℝ) + q < z) :
    ∃ (P : DeepParams m q s z θ) (c C : ℝ),
      0 < c ∧ c < (z - θ) / 2 - m ∧ c < 2 ∧ 0 < C ∧
      ∀ J, deepCost m ((z - θ) / 2 - m) P.kappa P.G J ≤ C * side J ^ c := by
  obtain ⟨P⟩ := exists_deepParams hs hθ hθq hθs hz
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min P.alpha_pos (by norm_num : (0 : ℝ) < 2))
  obtain ⟨hcα, hc₂⟩ := lt_min_iff.mp hc'
  obtain ⟨C, hC, hJ⟩ := P.cost_bound hc hcα hc₂
  exact ⟨P, c, C, hc, hcα, hc₂, hC, hJ⟩

end NullSections
