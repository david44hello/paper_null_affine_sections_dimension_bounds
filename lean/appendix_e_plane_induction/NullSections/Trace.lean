-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies
public import NullSections.FlagPoint
public import NullSections.FlagIndex
public import NullSections.FlagLimit
public import NullSections.FlagFull
public import NullSections.FlagNull

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j q : ℕ} {P : Chart k m} {T : FlagLaws k m q}
  {s B M : ℝ} {hq : q ≤ k}

/-- Bounded flag densities vanish in the limit on the sampled null sections.
The dominating function can depend on the truncation height. -/
theorem flag_vanish (ht : Truncations P hq T) (hj : 1 ≤ j) (hjq : j ≤ q)
    (hv : P.Valid j s B M) {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (r : ℕ) :
    Tendsto (fun n => (flagPair P T ψ r n).toReal) atTop (𝓝 0) := by
  obtain ⟨R,hR,hbound⟩ := flag_radius hq hv.compact
  let V := Metric.closedBall (0 : E q) R
  let bound := (r:ℝ≥0∞) * volume V
  let F := fun (n : ℕ) (ω : Draw k m) =>
    flagValue ψ n (PA ω.1.1 ω.1.2) (T r ω.1.1 ω.2)
  have hb (n : ℕ) : F n ≤ᵐ[draws P] fun _ => bound := by
    filter_upwards [ht.dominated] with ω hω
    exact flag_value_le hs n _ (flag_compact hq _ _ hv.compact) (hω r)
      Metric.isClosed_closedBall.measurableSet (fun _ hy _ => (hbound _ _ hy).2)
  have hfin : (∫⁻ _ω, bound ∂draws P) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      measure_closedBall_lt_top.ne) (measure_ne_top _ _)
  have hl : ∀ᵐ ω ∂draws P, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [ht.dominated,flag_null hq hj hjq hv] with ω hω hz
    exact flag_value_zero hs _ (flag_compact hq _ _ hv.compact) (hω r) hz
  have hr := tendsto_lintegral_of_dominated_convergence (F := F) (f := fun _ => 0)
    (fun _ => bound) (measurable_flag_sample ht hs r) hb hfin hl
  rw [lintegral_zero] at hr
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hr
  rw [ENNReal.toReal_zero] at h
  exact h

/-- Existence of truncations with integrated square estimates. The average has ball exponent m + g
with q < g ≤ q + 1, and the outputs have ball exponent m - h with 0 ≤ h < g. For the individual
measures only the masses are bounded, no ball exponent is assumed. Proved in FlagSourceProof.lean,
theorem flag_source. -/
def FlagSource : Prop :=
  ∀ (k m q : ℕ) (P : Chart k m) (g h B M : ℝ), 1 ≤ m → ∀ hq : q < k,
    (q:ℝ) < g → g ≤ (q:ℝ)+1 → 0 ≤ h → h < g → 0 < B → 0 < M →
    IsCompact P.K → P.avg P.Kᶜ = 0 → P.ξ = matrixLaw k m B →
    AllScaleBallBound P.avg ((m:ℝ)+g) M →
    (∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M) →
    (∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) ((m:ℝ)-h) M) →
    ∃ T : FlagLaws k m q, Truncations P hq.le T ∧
      (∀ r A U, IsFiniteMeasure (T r A U)) ∧ FlagEnergy P T g h

/-- The square estimates FlagEnergy with h < g give the modulus FlagModulus between consecutive
mollifications. Proved in TraceEnergy.lean, theorem energy_modulus. -/
def EnergyModulus : Prop :=
  ∀ {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q} {hq : q ≤ k} {g h : ℝ},
    h < g → Truncations P hq T → (∀ r A U, IsFiniteMeasure (T r A U)) →
      FlagEnergy P T g h → FlagModulus P T

/-- The mollified pairing vanishes at a positive rate for every permitted pair of
exponents. The bound on the individual measures enters only through their masses. -/
theorem fixed_source_of_flags (source : FlagSource) (modulus : EnergyModulus) {b m j : ℕ} {h : ℝ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hh : 0 ≤ h) : FixedSource b m j h := by
  intro R p g B M hp' hg' hB hc hξ ha ho
  rcases eq_or_lt_of_le (show 0 ≤ R.mass from zero_le) with he|hpos
  · intro ψ _ _
    exact ⟨1,one_pos,Eventually.of_forall fun n =>
      (pairing_zero R he.symm ψ n).le.trans zero_le⟩
  obtain ⟨hjg,hhg⟩ := max_lt_iff.mp hg'
  have hgb := avg_dim_bound hpos (hh.trans_lt hhg) hc.pos ha
  obtain ⟨q,hjq,hq,hqg,hgq⟩ := flag_index hj hjg hgb
  have hv := hc.valid 0 R rfl
  obtain ⟨T,ht,hfinite,henergy⟩ := source b m q R g h B M hm hq
    hqg hgq hh hhg hB hc.pos hv.compact hv.avg_on_K hξ ha hv.bounded ho
  exact deep_of_flag_limits (modulus hhg ht hfinite henergy)
    (fun _ hs r => flag_vanish ht hj hjq hv hs r) (fun _ hs => flag_pair_full ht hs)

end NullSections
