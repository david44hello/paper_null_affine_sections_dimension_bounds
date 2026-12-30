-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MomentAssemble
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### The moment contradiction along a sequence of depths

Subpower costs for the assembled estimate.

The depth is `N n`. The letter `J` is reserved for the spatial rank coefficient
in `MomentAssemble.assemble_powers`. All degrees and exponents are fixed.
-/

namespace MomentSlow

open MomentAssemble NormalMoments MinorAlgebra

variable {N : ℕ → ℕ} {B C K J L b R : ℕ → ℝ} {k h D : ℕ} {a i c κ ρ δ : ℝ}

theorem slow_planeCost (hN : Tendsto N atTop atTop) (hB : Slow N B) (k h D : ℕ) :
    Slow N (fun n ↦ planeCost k h D (B n)) :=
  ((Slow.const hN (21 ^ k)).mul (hB.pow h)).mul (Slow.const hN (momentGeom ((D : ℝ) - k)))

/-- The shear and fine estimates use the same maximum, taken before the
geometric sum. The absolute value estimate does not require a sign for `C`. -/
theorem slow_bandCost (hN : Tendsto N atTop atTop) (hB : Slow N B) (hC : Slow N C)
    (k h D : ℕ) (a i : ℝ) :
    Slow N (fun n ↦ bandCost k h D (B n) (C n) a i) := by
  have hmax : Slow N (fun n ↦ max (planeCost k h D (B n)) (C n)) := by
    intro ε hε
    filter_upwards [slow_planeCost hN hB k h D ε hε, hC ε hε] with n hp hc
    rcases le_total (planeCost k h D (B n)) (C n) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  exact (Slow.const hN (wordCount k D)).mul (hmax.mul (Slow.const hN (momentGeom (a - i))))

theorem slow_coarseCost (hN : Tendsto N atTop atTop) (hB : Slow N B)
    (hK : Slow N K) (hJ : Slow N J) (k h D : ℕ) :
    Slow N (fun n ↦ wordCount k D * planeCost k h D (B n) * K n * J n) :=
  (((Slow.const hN (wordCount k D)).mul (slow_planeCost hN hB k h D)).mul hK).mul hJ

theorem slow_errorCost (hN : Tendsto N atTop atTop) (hB : Slow N B)
    (hL : Slow N (fun n ↦ (L n)⁻¹)) (k D : ℕ) :
    Slow N (fun n ↦ errorCost k D (B n) (L n)) := by
  simp only [errorCost, div_eq_mul_inv]
  exact ((((Slow.const hN 3).mul hB).pow k).mul (Slow.const hN D)).mul
    ((Slow.const hN ((k : ℝ) ^ D)).mul hL)

/-- One exceptional set for each pair of a center and an ordered word. -/
theorem slow_exceptionCost (hN : Tendsto N atTop atTop) (hB : Slow N B) (k D : ℕ) :
    Slow N (fun n ↦ wordCount k D * (3 * B n) ^ k) :=
  (Slow.const hN (wordCount k D)).mul (((Slow.const hN 3).mul hB).pow k)

theorem eventually_lower (hb : Slow N (fun n ↦ (b n)⁻¹)) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < b n → side (N n) ^ δ ≤ b n := by
  filter_upwards [hb δ hδ] with n hn hb'
  rw [abs_of_pos (inv_pos.mpr hb'), Real.rpow_neg (side_pos _).le] at hn
  exact (inv_le_inv₀ hb' (Real.rpow_pos_of_pos (side_pos _) _)).mp hn

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → ℝ}

/-- Uniform in the finite measure, the two sets, the observable and the rounded
radius at each depth. `W` pays for the discarded sets. In particular
`slow_exceptionCost` supplies it for one set per center and word. -/
theorem eventually_no_bound (hN : Tendsto N atTop atTop)
    (hp : MomentPowers k c κ a i ρ δ) (hi : 0 ≤ i) (ha : i < a) (hh : h ≤ k)
    (D : ℕ) (hB : Slow N B) (hC : Slow N C) (hK : Slow N K) (hJ : Slow N J)
    (hL : Slow N (fun n ↦ (L n)⁻¹)) (hb : Slow N (fun n ↦ (b n)⁻¹)) (hW : Slow N W) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (S E : Set Ω)
      (T : Ω → ℝ) (r : ℝ), side (N n) ^ ρ ≤ r → r ≤ 2 * side (N n) ^ ρ →
      0 < b n → b n ≤ μ.real S →
      μ.real E ≤ W n * side (N n) ^ κ * r ^ (-(k : ℝ)) →
      (∀ᵐ x ∂μ.restrict S, b n ≤ |T x|) →
      ¬ Bound (μ.restrict (S \ E)) T
        (bandCost k h D (B n) (C n) a i * r ^ (a - i))
        (bandCost k h D (B n) (C n) a i * r ^ (-(h : ℝ)/2) * (side (N n) ^ c) ^ (a - i))
        (wordCount k D * planeCost k h D (B n) * K n * J n * r ^ (2*a - i + 1))
        (errorCost k D (B n) (L n) * side (N n) ^ κ * r ^ (-(k : ℝ) - 1)) := by
  filter_upwards [hN.eventually (hp.eventually_contradiction (Ω := Ω) hi ha),
    eventually_lower hb hp.delta_pos, slow_bandCost hN hB hC k h D a i δ hp.delta_pos,
    slow_coarseCost hN hB hK hJ k h D δ hp.delta_pos,
    slow_errorCost hN hB hL k D δ hp.delta_pos, hW δ hp.delta_pos]
    with n hno hlower hband hcoarse herr hex
  intro μ inst S E T r hr hr' hb' hm he ht hbound
  have hside := side_pos (N n)
  have hr0 := (Real.rpow_nonneg hside.le ρ).trans hr
  have hfloor := hlower hb'
  obtain ⟨M, F, U, Z, hsplit, hM, hF, hU, hZ⟩ := hbound.for_powers hr0
    ((le_abs_self _).trans hband) ((le_abs_self _).trans hcoarse)
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans herr) (Real.rpow_nonneg hside.le κ))
  refine hno μ S E T M F U Z r h (Nat.cast_nonneg _) (Nat.cast_le.mpr hh)
    hr hr' (hfloor.trans hm) (he.trans ?_) (ht.mono fun _ hx ↦ hfloor.trans hx)
    hsplit hM hF hU hZ
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hex) (by positivity)) (by positivity)

variable {μ : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (μ n)] {S : ℕ → Set Ω}

/-- When the four estimates already hold on the test sets, no exceptional
set or bound on the total mass is needed. -/
theorem contradiction_of_bound {T : ℕ → Ω → ℝ}
    (hN : Tendsto N atTop atTop) (hp : MomentPowers k c κ a i ρ δ)
    (hi : 0 ≤ i) (ha : i < a) (hh : h ≤ k) (hB : Slow N B) (hC : Slow N C)
    (hK : Slow N K) (hJ : Slow N J) (hL : Slow N (fun n ↦ (L n)⁻¹))
    (hb : Slow N (fun n ↦ (b n)⁻¹))
    (hr : ∀ᶠ n in atTop, side (N n) ^ ρ ≤ R n ∧ R n ≤ 2 * side (N n) ^ ρ)
    (htest : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ (μ n).real (S n) ∧
      ∀ᵐ x ∂(μ n).restrict (S n), b n ≤ |T n x|)
    (hbound : ∀ᶠ n in atTop, Bound ((μ n).restrict (S n)) (T n)
      (bandCost k h D (B n) (C n) a i * R n ^ (a - i))
      (bandCost k h D (B n) (C n) a i * R n ^ (-(h : ℝ)/2) * (side (N n) ^ c) ^ (a - i))
      (wordCount k D * planeCost k h D (B n) * K n * J n * R n ^ (2*a - i + 1))
      (errorCost k D (B n) (L n) * side (N n) ^ κ * R n ^ (-(k : ℝ) - 1))) : False := by
  have hno := eventually_no_bound (Ω := Ω) hN hp hi ha hh D hB hC hK hJ hL hb Slow.one
  obtain ⟨n, hn, ⟨hr₁, hr₂⟩, ⟨hpos, hm, ht⟩, hcost⟩ :=
    (hno.and (hr.and (htest.and hbound))).exists
  refine hn (μ n) (S n) ∅ (T n) (R n) hr₁ hr₂ hpos hm ?_ ht ?_
  · rw [measureReal_empty]
    have hs := side_pos (N n)
    have hr0 := (Real.rpow_nonneg hs.le ρ).trans hr₁
    positivity
  · simpa only [sdiff_empty] using hcost

/-- Apply the sequence obstruction directly to the grid estimates. A grid and
its exceptional set are needed only at sufficiently large depths. The budget
for `F` allows one exceptional set of mass at most `side (N n) ^ κ` per
center and word. One may use `F = ∅` if all extensions are small on `S n`. -/
theorem contradiction_of_gridBands {α : Type*} {m z θ : ℝ} {X : ℕ → ℝ}
    {T : ℕ → Ω → (α → ℝ) →ₗ[ℝ] ℝ} {φ : ℕ → α → ℝ}
    (hN : Tendsto N atTop atTop) (hp : MomentPowers k c κ a i ρ δ)
    (hi : 0 ≤ i) (ha : i < a) (ha' : a = (z - θ)/2 - m) (hh : h ≤ k) (hD : k < D)
    (hB : Slow N B) (hC : Slow N C) (hK : Slow N K) (hJ : Slow N J)
    (hL : Slow N (fun n ↦ (L n)⁻¹)) (hb : Slow N (fun n ↦ (b n)⁻¹))
    (hr : ∀ᶠ n in atTop, side (N n) ^ ρ ≤ R n ∧ R n ≤ 2 * side (N n) ^ ρ)
    (htest : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ (μ n).real (S n) ∧
      ∀ᵐ x ∂(μ n).restrict (S n), b n ≤ |T n x (φ n)|)
    (hrank : ∀ᶠ n in atTop, 0 ≤ X n ∧ X n ≤ J n * R n ^ (z - m - θ + h + 1))
    (hgrid : ∀ᶠ n in atTop, 1 ≤ B n ∧ 0 ≤ K n ∧ 0 < L n ∧
      ∃ (A : Set (E k)) (g : PlaneGrid A (B n) (R n)) (y : α → E k)
        (u : Fin (h + 1) → α → ℝ) (s : Fin h → Fin k) (F : Set Ω),
        Function.support (φ n) ⊆ y ⁻¹' A ∧
        (μ n).real F ≤ wordCount k D * (3 * B n) ^ k * side (N n) ^ κ * R n ^ (-(k : ℝ)) ∧
        (∀ᵐ x ∂(μ n).restrict (S n \ F), L n ≤ |(minor (momentRows (T n x) y u) s).det|) ∧
        (∀ᵐ x ∂(μ n).restrict (S n \ F),
          SmallExtensions g (T n x) y (φ n) u s D (side (N n) ^ κ)) ∧
        GridBands ((μ n).restrict (S n \ F)) g (T n) y (φ n) D h (side (N n) ^ c) a i
          (C n) (K n * X n * R n ^ (-m - i))) : False := by
  have hno := eventually_no_bound (Ω := Ω) hN hp hi ha hh D hB hC hK hJ hL hb
    (slow_exceptionCost hN hB k D)
  have hlim := (side_power_small hp.rho_pos).const_mul 2
  rw [mul_zero] at hlim
  have hsmall := hN.eventually (hlim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨n, hn, hs, ⟨hr₁, hr₂⟩, ⟨hpos, hm, ht⟩, ⟨hx, hX⟩, hg⟩ :=
    (hno.and (hsmall.and (hr.and (htest.and (hrank.and hgrid))))).exists
  obtain ⟨hBn, hKn, hLn, A, g, y, u, s, F, hsupp, hF, hminor, hext, hbands⟩ := hg
  have ht₀ := (side_pos (N n)).le
  exact hn (μ n) (S n) F (fun x ↦ T n x (φ n)) (R n) hr₁ hr₂ hpos hm hF ht
    (assemble_powers hBn (hr₂.trans (le_of_lt hs)) hD (Real.rpow_nonneg ht₀ c)
      ha ha' hKn hx hX hLn (Real.rpow_nonneg ht₀ κ) hsupp hminor hext hbands)

end MomentSlow

end NullSections
