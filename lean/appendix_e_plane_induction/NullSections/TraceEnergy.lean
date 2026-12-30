-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Trace
public import NullSections.Integrated
public import NullSections.FlagPush
public import NullSections.MeasurableFreq
public import NullSections.Multiplier
public import NullSections.FreqEnergy
public import NullSections.FourierDiff

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The statement EnergyModulus holds. Cauchy's inequality on each annulus turns the square bounds
into a power modulus for the mollified pairings at consecutive levels. -/
theorem energy_modulus : EnergyModulus := by
  intro k m q P T hq g h hgh ht finite energy ψ hs _
  obtain ⟨C,hC,hprod⟩ := energy_product finite energy
  obtain ⟨D,hD,hψ⟩ := multiplier hs
  let μ := P.ξ.prod (frameLaw k)
  let f (M n : ℕ) (x : Mat k m × Ortho k) :=
    smoothPair ((T M x.1 x.2).map Prod.fst) (P.out x.1) ψ n
  let a (M i : ℕ) (x : Mat k m × Ortho k) :=
    freqProduct ((T M x.1 x.2).map Prod.fst) (P.out x.1) i
  have hf (M n : ℕ) : Measurable (f M n) :=
    measurable_smooth_pair ht finite hs M n (measurable_flag_sample ht hs M n)
  have ha (M i : ℕ) : Measurable (a M i) := measurable_freq_product ht finite M i
  have hfint (M n : ℕ) : (∫⁻ x, f M n x ∂μ) = flagPair P T ψ M n := by
    rw [flag_pair_iterated ht finite hs M n (measurable_flag_sample ht hs M n)]
    exact lintegral_prod _ (hf M n).aemeasurable
  have hfin (M n : ℕ) : (∫⁻ x, f M n x ∂μ) ≠ ∞ :=
    (hfint M n).trans_ne (flag_pair_finite ht hs M n)
  have hsum (M i : ℕ) : (∫⁻ x, a M i x ∂μ) ≤ ENNReal.ofReal (C * side i^((g-h)/2)) :=
    (lintegral_prod _ (ha M i).aemeasurable).trans_le (hprod M i)
  have hd (M n : ℕ) (x : Mat k m × Ortho k) :
      ENNReal.ofReal |(f M (n+1) x).toReal - (f M n x).toReal| ≤
        ∑' i : ℕ, ENNReal.ofReal (D*taper n i)*a M i x := by
    haveI : IsFiniteMeasure (T M x.1 x.2) := finite M _ _
    haveI : IsFiniteMeasure (P.out x.1) :=
      inferInstanceAs (IsFiniteMeasure ((P.σ x.1).map (PA x.1)))
    exact smooth_difference ((T M x.1 x.2).map Prod.fst) (P.out x.1) hs hD hψ n
  obtain ⟨c,K,hc,hK,hstep⟩ := integrated_modulus f a hf ha hfin
    (half_pos (sub_pos.mpr hgh)) hC hD hsum hd
  refine ⟨c,K,hc,hK,fun M n => ?_⟩
  rw [← hfint, ← hfint]
  exact hstep M n

end NullSections
