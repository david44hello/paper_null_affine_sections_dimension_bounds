-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FlagBands

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q j : ℕ} {s z θ M B : ℝ} {R : ClassOf k m}
  {p : DeepParams m q s z θ}

/-- The tube input is used for the fine bands. The low and intermediate
bands are handled by the two localized square estimates. -/
theorem FlagConstruction.bands (h : FlagConstruction R M p)
    (wave : Tube.WaveKakeya (m+1)) (hm : 1 ≤ m) :
    BandConstruction R M p := by
  intro r
  obtain ⟨l,K,W,I,hl,hslow,hflag⟩ := h r
  obtain ⟨C,hC,hline⟩ := fine_cost_of_line_input (k := k) (Ω := I.Ω)
    wave hm p I.μ I.ω I.β I.N I.hC I.hB I.hL I.hR I.hH I.balls
  let H (i : ℕ) := |K i| * (C+1)
  have hh : Slow r.level H := hslow.abs.mul (Slow.const r.tendsto_level _)
  have hlo (i : ℕ) : |K i| ≤ |H i| := by
    have hK : 0 ≤ |K i| := abs_nonneg _
    exact (le_mul_of_one_le_right hK (show 1 ≤ C+1 by linarith)).trans (le_abs_self _)
  have hl0 : 0 ≤ l := by linarith [p.dim_add_m_lt_z, Nat.cast_nonneg (α := ℝ) m]
  refine ⟨l,H,W,hl,hh,?_,?_⟩
  · filter_upwards [hflag] with i hi n _
    obtain ⟨F,hF⟩ := hi
    exact (hF.spectrum.cap p.dim_lt_s hl0 n).trans (mul_le_mul_of_nonneg_right
      (hlo i) (tsum_nonneg fun _ ↦ capTerm_nonneg _ _ _ _ _ _ _))
  filter_upwards [hflag] with i hi
  obtain ⟨F,hF⟩ := hi
  have hr := side_pos (r.level i)
  refine ⟨F,hF.represents,hF.discarded.trans
    (div_le_div_of_nonneg_right (hlo i) (by positivity)),?_,?_⟩
  · intro n hn
    have ht := side_pos n
    exact (hF.middle n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlo i) (middleWeight_nonneg _ _)) (by positivity))
  intro n hn
  obtain ⟨hint,hcost⟩ := hline F _ _ n (hF.lines n hn)
  refine ⟨hint,hcost.trans ?_⟩
  have ht := side_pos n
  rw [abs_abs]
  have hC' : |K i| * C ≤ |H i| :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans
      (le_abs_self _)
  rw [mul_assoc C, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC' (by positivity)

theorem FlagConstruction.zero (h : FlagConstruction R M p)
    (wave : Tube.WaveKakeya (m+1)) (hm : 1 ≤ m)
    (hjq : j ≤ q) (hM : 0 < M) (hv : ∀ n P, R n P → P.Valid j s B M) :
    DeepZero R z :=
  deep_zero_of_bands (h.bands wave hm) hjq hM hv

/-- For the length-zero conclusion in the stated dimension range, the
only open argument here is constructing the projection and line data. -/
theorem length_bound_of_flags (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ m+2)
    (wave : Tube.WaveKakeya (m+1))
    (h : ∀ s : ℝ, (m:ℝ)+1 < s → s < (dimH K).toReal →
      ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
      ∀ z : ℝ, s+m ≤ z → z < 2*s →
      ∃ p : DeepParams m 1 s z 0, FlagConstruction (largeProblems k m 1 s B M C) M p) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal ((m:ℝ)+1) := by
  apply length_bound_of_bands K hK hm hk hH
  intro x hx hxH B M C hb hM hc y hy hy'
  obtain ⟨p,hp⟩ := h x hx hxH B M C hb hM hc y hy hy'
  exact ⟨p,hp.bands wave hm⟩

end NullSections
