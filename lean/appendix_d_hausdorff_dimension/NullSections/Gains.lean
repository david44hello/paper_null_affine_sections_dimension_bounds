-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {z α : ℝ} {R : ClassOf k m}

/-- Smallness by some positive power of the dyadic side indexed by J. -/
def PowerSmall (J : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, |f i| ≤ side (J i) ^ c

/-- A loss bounded by every fixed negative power of the finer side. -/
def Slow (J : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |L i| ≤ side (J i) ^ (-ε)

variable {J : ℕ → ℕ} {f g : ℕ → ℝ}

theorem PowerSmall.mono (h : PowerSmall J g)
    (hle : ∀ᶠ i in atTop, |f i| ≤ |g i|) : PowerSmall J f := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hle] with i hi hle' using hle'.trans hi

theorem Slow.const (h : Tendsto J atTop atTop) (C : ℝ) : Slow J (fun _ ↦ C) := by
  intro ε hε
  simpa only [Real.rpow_zero, mul_one] using
    h.eventually (absorb_constant (C := |C|) (show -ε < 0 by linarith))

theorem Slow.mul (hf : Slow J f) (hg : Slow J g) : Slow J (fun i ↦ f i * g i) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with i hi hj
  rw [abs_mul]
  refine (mul_le_mul hi hj (abs_nonneg _) (Real.rpow_nonneg (side_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (side_pos _)]
  ring_nf

theorem PowerSmall.mul_slow (hf : PowerSmall J f) (hg : Slow J g) :
    PowerSmall J (fun i ↦ f i * g i) := by
  obtain ⟨c,hc,h⟩ := hf
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [h,hg _ (half_pos hc)] with i hi hj
  rw [abs_mul]
  refine (mul_le_mul hi hj (abs_nonneg _) (Real.rpow_nonneg (side_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (side_pos _)]
  ring_nf

theorem PowerSmall.add (hJ : Tendsto J atTop atTop) (hf : PowerSmall J f)
    (hg : PowerSmall J g) : PowerSmall J (fun i ↦ f i + g i) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,h'⟩ := hg
  have hm := lt_min hc hd
  refine ⟨min c d/2,half_pos hm,?_⟩
  filter_upwards [h,h',hJ.eventually (absorb_constant (C := 2) (half_lt_self hm))] with i hi hj hk
  refine (abs_add_le _ _).trans ((add_le_add hi hj).trans (le_trans ?_ hk))
  rw [two_mul]
  exact add_le_add
    (Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) (min_le_left _ _))
    (Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) (min_le_right _ _))

/-- Any fixed polynomial in the original inverse side is a subpower loss at
the deeper side. -/
theorem DeepChain.slow_original (r : DeepChain R z) (C : ℝ) :
    Slow r.level (fun i ↦ side (r.n i) ^ C) := by
  intro ε hε
  filter_upwards [r.level_small hε (-C)] with i hi
  have hi' := inv_anti₀ (Real.rpow_pos_of_pos (side_pos _) _) hi
  rw [Real.rpow_neg (side_pos _).le, inv_inv] at hi'
  rw [abs_of_pos (Real.rpow_pos_of_pos (side_pos _) _), Real.rpow_neg (side_pos _).le]
  exact hi'

/-- The finite set of derivative orders admits a single gain, even when
no quantitative lower bound on the gains is known. -/
theorem finite_gain {ι : Type} [Finite ι] (J : ℕ → ℕ) (u : ι → ℕ → ℝ)
    (hu : ∀ a, PowerSmall J (u a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ a, |u a i| ≤ side (J i) ^ c := by
  classical
  have := Fintype.ofFinite ι
  unfold PowerSmall at hu
  choose d hd he using hu
  by_cases hn : Nonempty ι
  · obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    refine ⟨d a,hd a,?_⟩
    filter_upwards [eventually_all.mpr he] with i hi b
    exact (hi b).trans (Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _)
      (ha b (Finset.mem_univ _)))
  exact ⟨1,one_pos,Eventually.of_forall fun _ a ↦ False.elim (hn ⟨a⟩)⟩

/-- The scalar derivatives that are still needed for the heat representation. -/
def HeatGains (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ r : DeepChain R z, ∀ j : ℕ, j < k+m → 2*(j:ℝ) < α →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ u ∈ Set.Icc (side (r.level i+j)^2) (side (r.level i)^2),
        |iteratedDeriv j (r.Q i).heat u| ≤ side (r.level i)^c

end NullSections
