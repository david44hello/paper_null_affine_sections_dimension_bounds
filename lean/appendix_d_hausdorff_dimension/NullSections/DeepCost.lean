-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gains
public import NullSections.DeepParams

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {m q : ℕ} {s z θ : ℝ} {J : ℕ → ℕ} {f g : ℕ → ℝ}

theorem Slow.mono (h : Slow J g) (hle : ∀ᶠ i in atTop, |f i| ≤ |g i|) : Slow J f := by
  intro ε hε
  filter_upwards [h ε hε,hle] with i hi hj using hj.trans hi

theorem Slow.abs (h : Slow J f) : Slow J (fun i ↦ |f i|) := by
  intro ε hε
  simpa only [abs_abs] using h ε hε

theorem Slow.add (hJ : Tendsto J atTop atTop) (hf : Slow J f) (hg : Slow J g) :
    Slow J (fun i ↦ f i + g i) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε),
    hJ.eventually (absorb_constant (C := 2) (show -ε < -(ε/2) by linarith))] with i hi hj ha
  exact (abs_add_le _ _).trans ((add_le_add hi hj).trans (by rwa [← two_mul]))

theorem Slow.sqrt (h : Slow J f) : Slow J (fun i ↦ Real.sqrt (f i)) := by
  intro ε hε
  filter_upwards [h (ε+ε) (by positivity)] with i hi
  have ht := side_pos (J i)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  refine ⟨by positivity,(le_abs_self _).trans (hi.trans_eq ?_)⟩
  rw [sq,← Real.rpow_add ht, neg_add]

theorem PowerSmall.of_deep_cost (hJ : Tendsto J atTop atTop) (p : DeepParams m q s z θ)
    (hg : Slow J g)
    (hf : ∀ᶠ i in atTop, |f i| ≤ g i * deepCost m ((z-θ)/2-m) p.kappa p.G (J i)) :
    PowerSmall J f := by
  let d := (min ((z-θ)/2-m) 2)/2
  have hpos := lt_min p.alpha_pos (by norm_num : (0:ℝ) < 2)
  have hd := half_pos hpos
  have hlt := half_lt_self hpos
  have hpow : PowerSmall J (fun i ↦ deepCost m ((z-θ)/2-m) p.kappa p.G (J i)) := by
    have hcost := p.eventually_cost_le hd (hlt.trans_le (min_le_left _ _))
      (hlt.trans_le (min_le_right _ _)) zero_le_one
    refine ⟨d,hd,?_⟩
    filter_upwards [hJ.eventually hcost] with i hi
    have hne : 0 ≤ deepCost m ((z-θ)/2-m) p.kappa p.G (J i) := by
      have := side_pos (J i)
      unfold deepCost
      dsimp
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun n _ ↦ ?_)
        (mul_nonneg (by positivity) (tsum_nonneg fun n ↦
          Real.rpow_nonneg (side_pos _).le _))) (by positivity)
      have := side_pos n
      positivity
    rw [abs_of_nonneg hne]
    rwa [one_mul] at hi
  apply (hpow.mul_slow hg).mono
  filter_upwards [hf] with i hi using hi.trans (by rw [mul_comm]; exact le_abs_self _)

/-- Comparing the square roots of the projected source energy and the test
energy costs the direction loss just once. -/
theorem middle_sqrt {t N B U : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    (h : N * B ≤ U * t ^ (z - (m + (q:ℝ)))) :
    Real.sqrt (t ^ ((q:ℝ)-θ) * B * (t ^ (-(m:ℝ)) * N)) ≤
      Real.sqrt U * t ^ ((z-θ)/2-m) := by
  have hmul := mul_le_mul_of_nonneg_left h
    (show 0 ≤ t ^ ((q:ℝ)-θ) * t ^ (-(m:ℝ)) by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ = t ^ ((q:ℝ)-θ) * t ^ (-(m:ℝ)) * (N * B) := by ring
    _ ≤ _ := hmul
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt hU, ← Real.rpow_add ht, mul_left_comm, ← Real.rpow_add ht,
        sq (t ^ _), ← Real.rpow_add ht]
      ring_nf

end NullSections
