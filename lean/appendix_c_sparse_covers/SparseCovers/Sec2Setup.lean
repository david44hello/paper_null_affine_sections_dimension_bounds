-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Common

/-!
# Section 2 Setup: Bundled hypotheses and order-0 base case for Lemma 2.1

Bundles the hypotheses of Lemma 2.1 into `Sec2Data m k`, defines the truncated derivative sums
`bandJ` and the inductive claim `CutoffGain ctx i` (`(2.3)`), provides subsequence extraction
`Sec2Data.subseq`, and proves the order-0 base case `cutoffGain_zero`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- Bundled hypotheses of Lemma 2.1 for a sequence of measures indexed by `q : ℕ`. -/
structure Sec2Data (m k : ℕ) where
  hm : 1 ≤ m
  hk : 1 ≤ k
  part : RadialDyadicPartition m
  hBand : HigherBandInputs k m part
  hTr : FractionalTraceInputs k m part
  B_chart : ℝ
  R_s : ℝ
  R_o : ℝ
  hB_chart : 0 < B_chart
  hR_s : 0 < R_s
  hR_o : 0 < R_o
  ℓ : ℕ → ℝ
  hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1
  hℓ_zero : Tendsto ℓ atTop (𝓝 0)
  μ : ℕ → Measure (Z k m)
  ξ : ℕ → Measure (Mat k m)
  ν : ℕ → ProbabilityTheory.Kernel (Mat k m) (E m)
  M_μ : ℕ → ℝ
  C_μ0 : ℕ → ℝ
  C_μ : ℕ → ℝ
  M_ξ : ℕ → ℝ
  C_ξ : ℕ → ℝ
  M_ν : ℕ → ℝ
  C_ν0 : ℕ → ℝ
  C_ν : ℕ → ℝ
  h_nn : ∀ q, 0 ≤ M_μ q ∧ 0 ≤ C_μ0 q ∧ 0 ≤ C_μ q ∧ 0 ≤ M_ξ q ∧ 0 ≤ C_ξ q ∧
    0 ≤ M_ν q ∧ 0 ≤ C_ν0 q ∧ 0 ≤ C_ν q
  h_sub : IsSubpower ℓ M_μ ∧ IsSubpower ℓ C_μ0 ∧ IsSubpower ℓ C_μ ∧ IsSubpower ℓ M_ξ ∧
    IsSubpower ℓ C_ξ ∧ IsSubpower ℓ M_ν ∧ IsSubpower ℓ C_ν0 ∧ IsSubpower ℓ C_ν
  θ : ℝ
  D_0 : ℝ
  B_0 : ℝ
  D : ℝ
  B_out : ℝ
  a : ℝ
  δ : ℝ
  hθ0 : 0 ≤ θ
  hθk : θ < k
  ha : 0 < a
  hδ : 0 < δ
  hα0 : 0 < (D_0 + B_0 - θ) / 2 - (m : ℝ)
  hα : 0 < (D + B_out - θ) / 2 - (m : ℝ)
  h_supp : ∀ q, μ q (Metric.closedBall 0 R_s)ᶜ = 0 ∧ μ q univ ≤ ENNReal.ofReal (M_μ q) ∧
    ξ q (matBox k m B_chart)ᶜ = 0 ∧ ξ q univ ≤ ENNReal.ofReal (M_ξ q) ∧
    AllScaleBallBound (ξ q) ((m * k : ℝ) - θ) (C_ξ q) ∧
    (∀ᵐ A ∂(ξ q), ν q A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      ν q A univ ≤ ENNReal.ofReal (M_ν q))
  h_all : ∀ q, AllScaleBallBound (μ q) D_0 (C_μ0 q) ∧
    ∀ᵐ A ∂(ξ q), AllScaleBallBound (ν q A) B_0 (C_ν0 q)
  h_fin : ∀ q (j : ℕ), (ℓ q) ^ a ≤ (2 : ℝ) ^ (-(j : ℤ)) →
    BallBoundAt (μ q) D (C_μ q) ((2 : ℝ) ^ (-(j : ℤ))) ∧
    ∀ᵐ A ∂(ξ q), BallBoundAt (ν q A) B_out (C_ν q) ((2 : ℝ) ^ (-(j : ℤ)))
  h_trace : ∃ C_tr > 0, ∀ᶠ q in atTop,
    ∫ p, hTr.trace (μ q) (ξ q) (ν q) p ∂(jointOutputMeasure (ξ q) (ν q)) ≤
      C_tr * (ℓ q) ^ δ

namespace Sec2Data

/-- Joint output measure `Λ_q`. -/
def Λ {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) : Measure (Mat k m × E m) :=
  jointOutputMeasure (ctx.ξ q) (ctx.ν q)

/-- Smoothness exponent `α = (D + B_out - θ) / 2 - m`. -/
def α {m k : ℕ} (ctx : Sec2Data m k) : ℝ :=
  (ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ)

/-- Coarse all-scale smoothness exponent `α_0 = (D_0 + B_0 - θ) / 2 - m`. -/
def α0 {m k : ℕ} (ctx : Sec2Data m k) : ℝ :=
  (ctx.D_0 + ctx.B_0 - ctx.θ) / 2 - (m : ℝ)

/-- Largest dyadic depth `j` with `2⁻ʲ ≥ (ℓ q)^a`. -/
def jMax {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) : ℕ :=
  ⌊Real.logb 2 ((ctx.ℓ q) ^ (-ctx.a))⌋₊

theorem jMax_spec {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) (j : ℕ) :
    j ≤ ctx.jMax q ↔ (ctx.ℓ q) ^ ctx.a ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  have hℓp : 0 < ctx.ℓ q := (ctx.hℓ_pos q).1
  have hℓ1 : ctx.ℓ q ≤ 1 := (ctx.hℓ_pos q).2
  have hpow_ge1 : 1 ≤ (ctx.ℓ q) ^ (-ctx.a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hℓp hℓ1 (by linarith [ctx.ha])
  have hlog_nn : 0 ≤ Real.logb 2 ((ctx.ℓ q) ^ (-ctx.a)) :=
    Real.logb_nonneg (by norm_num) hpow_ge1
  unfold jMax
  rw [Nat.le_floor_iff hlog_nn, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [Real.rpow_neg hℓp.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
  constructor
  · intro h
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp (by simpa using h)
  · intro h
    have h' := (inv_le_inv₀ (by positivity) (by positivity)).mpr h
    simpa using h'

/-- Truncated derivative sum `J_b(φ)` at step `q`. -/
def bandJ {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) (φ : E k → ℝ) : Mat k m × E m → ℝ :=
  truncSum ctx.part (ctx.jMax q) (ctx.μ q) b φ

/-- Pass `Sec2Data` to a strictly increasing subsequence `sub : ℕ → ℕ`. -/
def subseq {m k : ℕ} (ctx : Sec2Data m k) (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    Sec2Data m k where
  hm := ctx.hm
  hk := ctx.hk
  part := ctx.part
  hBand := ctx.hBand
  hTr := ctx.hTr
  B_chart := ctx.B_chart
  R_s := ctx.R_s
  R_o := ctx.R_o
  hB_chart := ctx.hB_chart
  hR_s := ctx.hR_s
  hR_o := ctx.hR_o
  ℓ := ctx.ℓ ∘ sub
  hℓ_pos := fun q ↦ ctx.hℓ_pos (sub q)
  hℓ_zero := ctx.hℓ_zero.comp hsub.tendsto_atTop
  μ := ctx.μ ∘ sub
  ξ := ctx.ξ ∘ sub
  ν := ctx.ν ∘ sub
  M_μ := ctx.M_μ ∘ sub
  C_μ0 := ctx.C_μ0 ∘ sub
  C_μ := ctx.C_μ ∘ sub
  M_ξ := ctx.M_ξ ∘ sub
  C_ξ := ctx.C_ξ ∘ sub
  M_ν := ctx.M_ν ∘ sub
  C_ν0 := ctx.C_ν0 ∘ sub
  C_ν := ctx.C_ν ∘ sub
  h_nn := fun q ↦ ctx.h_nn (sub q)
  h_sub := ⟨fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.2.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.2.2.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.2.2.2.2.1 ε hε),
    fun ε hε ↦ hsub.tendsto_atTop.eventually (ctx.h_sub.2.2.2.2.2.2.2 ε hε)⟩
  θ := ctx.θ
  D_0 := ctx.D_0
  B_0 := ctx.B_0
  D := ctx.D
  B_out := ctx.B_out
  a := ctx.a
  δ := ctx.δ
  hθ0 := ctx.hθ0
  hθk := ctx.hθk
  ha := ctx.ha
  hδ := ctx.hδ
  hα0 := ctx.hα0
  hα := ctx.hα
  h_supp := fun q ↦ ctx.h_supp (sub q)
  h_all := fun q ↦ ctx.h_all (sub q)
  h_fin := fun q ↦ ctx.h_fin (sub q)
  h_trace := by
    rcases ctx.h_trace with ⟨C_tr, hC_tr, hev⟩
    exact ⟨C_tr, hC_tr, hsub.tendsto_atTop.eventually hev⟩

/-- Inductive claim `(2.3)` (`eq:cutoffgain`) at derivative order `i`. -/
def CutoffGain {m k : ℕ} (ctx : Sec2Data m k) (i : ℕ) : Prop :=
  ∃ c_i : ℝ, 0 < c_i ∧ ∀ᶠ q in atTop,
    ∀ (b : OutputMultiIndex m) (φ : E k → ℝ),
      b.length = i → Measurable φ → (∀ y, |φ y| ≤ 1) →
      ∫ p, |ctx.bandJ q b φ p| ∂(ctx.Λ q) ≤ (ctx.ℓ q) ^ c_i

/-- Order-0 base case of `(2.3)`: follows from `∫ T_0 dΛ = O(ℓ^δ)` and the fine band tail
`∑_{2⁻ʲ < ℓᵃ} ‖g_{t, φ}‖_{L¹(Λ)} ≤ ℓ^{a α_0 - o(1)}`. -/
theorem cutoffGain_zero {m k : ℕ} (ctx : Sec2Data m k) : ctx.CutoffGain 0 := by
  obtain ⟨C_tr, hC_tr_pos, htr_ev⟩ := ctx.h_trace
  obtain ⟨C_b, hCb_pos, hCb⟩ :=
    ctx.hBand.band_sup_sq ctx.B_chart ctx.R_s ctx.R_o 1 ctx.hB_chart ctx.hR_s ctx.hR_o
      zero_lt_one 0 ctx.θ ctx.D_0 ctx.B_0 ctx.hθ0 ctx.hθk
  have hα0_pos : 0 < ctx.α0 := ctx.hα0
  let c0 : ℝ := min (ctx.δ / 2) (ctx.a * ctx.α0 / 2)
  have hc0_pos : 0 < c0 := lt_min (half_pos ctx.hδ) (half_pos (mul_pos ctx.ha hα0_pos))
  -- Build a subpower upper bound for the fine tail coefficient
  let C_geom : ℝ := (1 - (2 : ℝ) ^ (-ctx.α0))⁻¹
  have h2α0_lt1 : (2 : ℝ) ^ (-ctx.α0) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα0_pos)
  have hCgeom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr h2α0_lt1)
  let K_sq : ℕ → ℝ := fun q ↦
    C_b * (ctx.C_μ0 q + ctx.M_μ q) ^ 2 * (ctx.C_ν0 q + ctx.M_ν q) * (ctx.C_ξ q + ctx.M_ξ q)
  have hKsq_nn : ∀ q, 0 ≤ K_sq q := fun q ↦ by
    dsimp only [K_sq]
    rcases ctx.h_nn q with ⟨h1, h2, _, h4, h5, h6, h7, _⟩
    positivity
  let K_tail : ℕ → ℝ := fun q ↦
    C_geom * Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q)
  have hKtail_nn : ∀ q, 0 ≤ K_tail q := fun q ↦ by
    dsimp only [K_tail]; positivity
  have hK_tail_sub : IsSubpower ctx.ℓ K_tail := by
    have hMμ := ctx.h_sub.1
    have hCμ0 := ctx.h_sub.2.1
    have hMξ := ctx.h_sub.2.2.2.1
    have hCξ := ctx.h_sub.2.2.2.2.1
    have hMν := ctx.h_sub.2.2.2.2.2.1
    have hCν0 := ctx.h_sub.2.2.2.2.2.2.1
    have h1 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_μ0 q + ctx.M_μ q) :=
      hCμ0.add ctx.hℓ_pos ctx.hℓ_zero hMμ
    have h2 : IsSubpower ctx.ℓ (fun q ↦ (ctx.C_μ0 q + ctx.M_μ q) ^ 2) := by
      have hr := h1.rpow ctx.hℓ_pos (p := 2) (by norm_num)
        (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.1 (ctx.h_nn q).1)
      refine hr.mono (Eventually.of_forall fun q ↦ ?_)
      simp [Real.rpow_two]
    have h3 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_ν0 q + ctx.M_ν q) :=
      hCν0.add ctx.hℓ_pos ctx.hℓ_zero hMν
    have h4 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_ξ q + ctx.M_ξ q) :=
      hCξ.add ctx.hℓ_pos ctx.hℓ_zero hMξ
    have hKsq_sub : IsSubpower ctx.ℓ K_sq := by
      have ha := (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C_b).mul ctx.hℓ_pos
        (Eventually.of_forall fun _ ↦ hCb_pos.le)
        (Eventually.of_forall fun q ↦ sq_nonneg _) h2
      have hb := ha.mul ctx.hℓ_pos
        (Eventually.of_forall fun q ↦ mul_nonneg hCb_pos.le (sq_nonneg _))
        (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.2.2.2.2.1 (ctx.h_nn q).2.2.2.2.2.1) h3
      exact hb.mul ctx.hℓ_pos
        (Eventually.of_forall fun q ↦ mul_nonneg (mul_nonneg hCb_pos.le (sq_nonneg _))
          (add_nonneg (ctx.h_nn q).2.2.2.2.2.2.1 (ctx.h_nn q).2.2.2.2.2.1))
        (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.2.2.1 (ctx.h_nn q).2.2.2.1) h4
    have hMξν : IsSubpower ctx.ℓ (fun q ↦ ctx.M_ξ q * ctx.M_ν q) :=
      hMξ.mul ctx.hℓ_pos (Eventually.of_forall fun q ↦ (ctx.h_nn q).2.2.2.1)
        (Eventually.of_forall fun q ↦ (ctx.h_nn q).2.2.2.2.2.1) hMν
    have hsqrt1 : IsSubpower ctx.ℓ (fun q ↦ Real.sqrt (ctx.M_ξ q * ctx.M_ν q)) := by
      refine (hMξν.rpow ctx.hℓ_pos (p := 1 / 2) (by norm_num)
        (Eventually.of_forall fun q ↦ mul_nonneg (ctx.h_nn q).2.2.2.1 (ctx.h_nn q).2.2.2.2.2.1)).mono
        (Eventually.of_forall fun q ↦ by rw [Real.sqrt_eq_rpow])
    have hsqrt2 : IsSubpower ctx.ℓ (fun q ↦ Real.sqrt (K_sq q)) := by
      refine (hKsq_sub.rpow ctx.hℓ_pos (p := 1 / 2) (by norm_num)
        (Eventually.of_forall hKsq_nn)).mono (Eventually.of_forall fun q ↦ by rw [Real.sqrt_eq_rpow])
    have hc1 := (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C_geom).mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ hCgeom_pos.le)
      (Eventually.of_forall fun q ↦ Real.sqrt_nonneg _) hsqrt1
    exact hc1.mul ctx.hℓ_pos
      (Eventually.of_forall fun q ↦ mul_nonneg hCgeom_pos.le (Real.sqrt_nonneg _))
      (Eventually.of_forall fun q ↦ Real.sqrt_nonneg _) hsqrt2
  have htr_small : ∀ᶠ q in atTop, C_tr * (ctx.ℓ q) ^ ctx.δ ≤ (1 / 2 : ℝ) * (ctx.ℓ q) ^ c0 := by
    have h1 := (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero (2 * C_tr)) (ctx.δ / 2) (half_pos ctx.hδ)
    filter_upwards [h1] with q hq
    have hℓp : 0 < ctx.ℓ q := (ctx.hℓ_pos q).1
    have hℓ1 : ctx.ℓ q ≤ 1 := (ctx.hℓ_pos q).2
    have hpow1 : (ctx.ℓ q) ^ (ctx.δ / 2) ≤ (ctx.ℓ q) ^ c0 :=
      Real.rpow_le_rpow_of_exponent_ge hℓp hℓ1 (min_le_left _ _)
    have hmul : 2 * C_tr * (ctx.ℓ q) ^ ctx.δ ≤ (ctx.ℓ q) ^ (ctx.δ / 2) := by
      calc 2 * C_tr * (ctx.ℓ q) ^ ctx.δ
          ≤ (ctx.ℓ q) ^ (-(ctx.δ / 2)) * (ctx.ℓ q) ^ ctx.δ := by gcongr
        _ = (ctx.ℓ q) ^ (ctx.δ / 2) := by rw [← Real.rpow_add hℓp]; ring_nf
    linarith
  have htail_small : ∀ᶠ q in atTop,
      K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0) ≤ (1 / 2 : ℝ) * (ctx.ℓ q) ^ c0 := by
    have h2 : IsSubpower ctx.ℓ (fun q ↦ 2 * K_tail q) :=
      (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero 2).mul ctx.hℓ_pos
        (Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun q ↦ by
          dsimp only [K_tail]; positivity) hK_tail_sub
    filter_upwards [h2 (ctx.a * ctx.α0 / 2) (half_pos (mul_pos ctx.ha hα0_pos))] with q hq
    have hℓp : 0 < ctx.ℓ q := (ctx.hℓ_pos q).1
    have hℓ1 : ctx.ℓ q ≤ 1 := (ctx.hℓ_pos q).2
    have hpow1 : (ctx.ℓ q) ^ (ctx.a * ctx.α0 / 2) ≤ (ctx.ℓ q) ^ c0 :=
      Real.rpow_le_rpow_of_exponent_ge hℓp hℓ1 (min_le_right _ _)
    have hmul : 2 * K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0) ≤ (ctx.ℓ q) ^ (ctx.a * ctx.α0 / 2) := by
      calc 2 * K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0)
          ≤ (ctx.ℓ q) ^ (-(ctx.a * ctx.α0 / 2)) * (ctx.ℓ q) ^ (ctx.a * ctx.α0) := by gcongr
        _ = (ctx.ℓ q) ^ (ctx.a * ctx.α0 / 2) := by rw [← Real.rpow_add hℓp]; ring_nf
    linarith
  refine ⟨c0, hc0_pos, ?_⟩
  filter_upwards [htr_ev, htr_small, htail_small] with q htr_q htr_sm htail_sm
  intro b φ hb0 hφm hφb
  have hb_nil : b = [] := List.eq_nil_of_length_eq_zero hb0
  subst hb_nil
  have hnn := ctx.h_nn q
  have hsupp := ctx.h_supp q
  have hall := ctx.h_all q
  have hΛ_fin : ctx.Λ q univ ≤ ENNReal.ofReal (ctx.M_ξ q * ctx.M_ν q) :=
    jointOutputMeasure_univ_le (ctx.ξ q) (ctx.ν q) hnn.2.2.2.1 hnn.2.2.2.2.2.1
      hsupp.2.2.2.1 (by filter_upwards [hsupp.2.2.2.2.2] with A hA using hA.2)
  haveI : IsFiniteMeasure (ctx.Λ q) := ⟨lt_of_le_of_lt hΛ_fin ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (ctx.μ q) := ⟨lt_of_le_of_lt hsupp.2.1 ENNReal.ofReal_lt_top⟩
  -- Trace weighted domination
  obtain ⟨_, _, htr_w⟩ :=
    ctx.hTr.trace_l2_and_weighted ctx.B_chart ctx.R_s ctx.R_o ctx.hB_chart ctx.hR_s ctx.hR_o
      ctx.θ ctx.D_0 ctx.B_0 ctx.hθ0 ctx.hθk ctx.hα0
  have htr_q_spec := htr_w (ctx.μ q) (ctx.ξ q) (ctx.ν q)
    (ctx.M_μ q) (ctx.C_μ0 q) (ctx.M_ξ q) (ctx.C_ξ q) (ctx.M_ν q) (ctx.C_ν0 q)
    hnn.1 hnn.2.1 hnn.2.2.2.1 hnn.2.2.2.2.1 hnn.2.2.2.2.2.1 hnn.2.2.2.2.2.2.1
    hsupp.1 hsupp.2.1 hall.1 hsupp.2.2.1 hsupp.2.2.2.1 hsupp.2.2.2.2.1
    (by filter_upwards [hsupp.2.2.2.2.2, hall.2] with A hA1 hA2 using ⟨hA1.1, hA1.2, hA2⟩)
  have hweighted := htr_q_spec.2.1 φ hφm hφb
  have hcont_band : ∀ j : ℕ, Continuous (dyadicBand ctx.part j (ctx.μ q) φ) := fun j ↦
    (contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) hsupp.1 hφm ⟨1, hφb⟩).continuous
  -- L¹ bound on each single dyadicBand j
  have hg_l1 : ∀ j : ℕ,
      ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ∂(ctx.Λ q) ≤
        ENNReal.ofReal (Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
          ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.α0) := by
    intro j
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    have h2j_le1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hsq := hCb j (ctx.μ q) (ctx.ξ q) (ctx.ν q)
      (ctx.M_μ q) (ctx.C_μ0 q) (ctx.M_ξ q) (ctx.C_ξ q) (ctx.M_ν q) (ctx.C_ν0 q) φ
      hnn.1 hnn.2.1 hnn.2.2.2.1 hnn.2.2.2.2.1 hnn.2.2.2.2.2.1 hnn.2.2.2.2.2.2.1
      hsupp.1 hsupp.2.1 (hall.1 _ h2j_pos h2j_le1) hsupp.2.2.1 hsupp.2.2.2.1
      (hsupp.2.2.2.2.1 _ h2j_pos h2j_le1)
      (by filter_upwards [hsupp.2.2.2.2.2, hall.2] with A hA1 hA2 using
        ⟨hA1.1, hA1.2, hA2 _ h2j_pos h2j_le1⟩) hφm hφb
    have hcont_g : Continuous (dyadicBand ctx.part j (ctx.μ q) φ) :=
      (contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) hsupp.1 hφm ⟨1, hφb⟩).continuous
    have hmeas_g : AEMeasurable (fun p ↦ ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p|)
        (ctx.Λ q) :=
      (ENNReal.continuous_ofReal.comp (continuous_abs.comp hcont_g)).measurable.aemeasurable
    have hsq_le : ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ^ (2 : ℝ) ∂(ctx.Λ q) ≤
        ENNReal.ofReal (K_sq q * ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ctx.α0)) := by
      have hsq' : ∫⁻ p, (⨆ (p' : Mat k m × E m) (_ : dist p' p ≤ 1 * (2 : ℝ) ^ (-(j : ℤ))),
            ENNReal.ofReal (‖iteratedFDeriv ℝ 0 (dyadicBand ctx.part j (ctx.μ q) φ) p'‖ ^ 2))
            ∂(ctx.Λ q) ≤
          ENNReal.ofReal (K_sq q * ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ctx.α0)) := by
        simpa only [Sec2Data.Λ, Sec2Data.α0, K_sq, Nat.cast_zero, sub_zero] using hsq
      refine (lintegral_mono fun p ↦ ?_).trans hsq'
      have hnorm0 : |dyadicBand ctx.part j (ctx.μ q) φ p| =
          ‖iteratedFDeriv ℝ 0 (dyadicBand ctx.part j (ctx.μ q) φ) p‖ := by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, hnorm0]
      exact le_iSup₂_of_le p (by simp) le_rfl
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (ctx.Λ q) (Real.HolderConjugate.two_two)
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hmeas_g
    simp only [one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at hcs
    have hpow_half : ∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt x) := by
      intro x hx
      rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
    calc ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ∂(ctx.Λ q)
        ≤ (ctx.Λ q univ) ^ ((1 : ℝ) / 2) *
            (∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ^ (2 : ℝ) ∂(ctx.Λ q)) ^ ((1 : ℝ) / 2) := by
          simpa using hcs
      _ ≤ (ENNReal.ofReal (ctx.M_ξ q * ctx.M_ν q)) ^ ((1 : ℝ) / 2) *
            (ENNReal.ofReal (K_sq q * ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ctx.α0))) ^ ((1 : ℝ) / 2) := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (ctx.M_ξ q * ctx.M_ν q)) *
            ENNReal.ofReal (Real.sqrt (K_sq q * ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ctx.α0))) := by
          rw [hpow_half _ (mul_nonneg hnn.2.2.2.1 hnn.2.2.2.2.2.1),
            hpow_half _ (mul_nonneg (hKsq_nn q) (by positivity))]
      _ = ENNReal.ofReal (Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
            ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.α0) := by
          have hsq_rpow : Real.sqrt (((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ctx.α0)) =
              ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.α0 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2j_pos.le]
            congr 1; ring
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul (hKsq_nn q),
            hsq_rpow, mul_assoc]
  -- Pointwise a.e. bound |bandJ q [] φ p| ≤ trace + ∑' k, |g_{k + jMax + 1}|
  have hpt : ∀ᵐ p ∂(ctx.Λ q),
      ENNReal.ofReal |ctx.bandJ q [] φ p| ≤
        ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) +
        ∑' n : ℕ, ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p| := by
    filter_upwards [hweighted] with p ⟨s, hs_sum, hs_le⟩
    have hsplit : HasSum (fun n : ℕ ↦ dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p)
        (s - ctx.bandJ q [] φ p) := by
      have h1 := (hasSum_nat_add_iff' (ctx.jMax q + 1)).mpr hs_sum
      simpa only [Sec2Data.bandJ, truncSum, iterPartialU] using h1
    have hband_le : ENNReal.ofReal |ctx.bandJ q [] φ p| ≤
        ENNReal.ofReal |s| + ENNReal.ofReal |s - ctx.bandJ q [] φ p| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        have := abs_sub_le (ctx.bandJ q [] φ p) s 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith)
    have htail_le : ENNReal.ofReal |s - ctx.bandJ q [] φ p| ≤
        ∑' n : ℕ, ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p| := by
      have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |∑ n ∈ Finset.range N,
          dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|) atTop
          (𝓝 (ENNReal.ofReal |s - ctx.bandJ q [] φ p|)) :=
        (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
          hsplit.tendsto_sum_nat
      refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
      calc ENNReal.ofReal |∑ n ∈ Finset.range N,
              dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|
          ≤ ENNReal.ofReal (∑ n ∈ Finset.range N,
              |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|) :=
            ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ n ∈ Finset.range N,
              ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p| :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ ∑' n : ℕ, ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p| :=
            ENNReal.sum_le_tsum _
    exact hband_le.trans (add_le_add (ENNReal.ofReal_le_ofReal hs_le) htail_le)
  -- Integrate hpt over Λ q
  have hband_cont : Continuous (ctx.bandJ q [] φ) := by
    unfold Sec2Data.bandJ truncSum
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) hsupp.1 hφm ⟨1, hφb⟩).continuous
  have hband_int : Integrable (fun p ↦ |ctx.bandJ q [] φ p|) (ctx.Λ q) := by
    have hbdd_sum : ∫⁻ p, ENNReal.ofReal |ctx.bandJ q [] φ p| ∂(ctx.Λ q) < ⊤ := by
      have hle_sum : ∫⁻ p, ENNReal.ofReal |ctx.bandJ q [] φ p| ∂(ctx.Λ q) ≤
          ∑ j ∈ Finset.range (ctx.jMax q + 1),
            ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ∂(ctx.Λ q) := by
        have hsum_eq : ∀ s : Finset ℕ,
            ∫⁻ p, (∑ j ∈ s, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p|) ∂(ctx.Λ q) =
              ∑ j ∈ s, ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part j (ctx.μ q) φ p| ∂(ctx.Λ q) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            simp only [Finset.sum_cons]
            have hm : Measurable (fun p ↦ ENNReal.ofReal |dyadicBand ctx.part a (ctx.μ q) φ p|) :=
              (ENNReal.continuous_ofReal.comp (continuous_abs.comp (hcont_band a))).measurable
            rw [lintegral_add_left hm, ih]
        rw [← hsum_eq (Finset.range (ctx.jMax q + 1))]
        refine lintegral_mono fun p ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        unfold Sec2Data.bandJ truncSum iterPartialU
        exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      refine lt_of_le_of_lt hle_sum ?_
      exact ENNReal.sum_lt_top.mpr fun j _ ↦ lt_of_le_of_lt (hg_l1 j) ENNReal.ofReal_lt_top
    exact ⟨(continuous_abs.comp hband_cont).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hbdd_sum⟩
  have htr_int : Integrable (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q)) (ctx.Λ q) := by
    have htr_l2 := htr_q_spec.1
    have hmeas_tr := (ctx.hTr.trace_measurable (ctx.μ q) (ctx.ξ q) (ctx.ν q))
    have htr_cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (ctx.Λ q) (Real.HolderConjugate.two_two)
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
      (ENNReal.continuous_ofReal.measurable.comp hmeas_tr).aemeasurable
    have htr_cs' : ∫⁻ p, ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) ∂(ctx.Λ q) ≤
        (ctx.Λ q univ) ^ (1 / (2 : ℝ)) *
          (∫⁻ p, ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) ^ (2 : ℝ) ∂(ctx.Λ q)) ^ (1 / (2 : ℝ)) := by
      simpa [ENNReal.one_rpow, lintegral_const] using htr_cs
    have hfin_tr : ∫⁻ p, ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) ∂(ctx.Λ q) < ⊤ := by
      refine lt_of_le_of_lt htr_cs' (ENNReal.mul_lt_top ?_ ?_)
      · exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _))
      · refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_))
        refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (lt_of_le_of_lt htr_l2 ENNReal.ofReal_lt_top)
        rw [ENNReal.ofReal_rpow_of_nonneg (ctx.hTr.trace_nonneg _ _ _ p) (by norm_num), Real.rpow_two]
    refine ⟨hmeas_tr.aestronglyMeasurable, ?_⟩
    have heq_enorm : (fun p ↦ ‖ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p‖ₑ) =
        (fun p ↦ ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p)) := by
      funext p
      exact Real.enorm_eq_ofReal (ctx.hTr.trace_nonneg _ _ _ p)
    rw [HasFiniteIntegral, heq_enorm]
    exact hfin_tr
  -- Geometric series sum for the fine tail
  have hgeom : (∑' n : ℕ, ENNReal.ofReal (Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
      ((2 : ℝ) ^ (-((n + (ctx.jMax q + 1) : ℕ) : ℤ))) ^ ctx.α0)) ≤
      ENNReal.ofReal (K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0)) := by
    have hfirst_lt : (2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ)) < (ctx.ℓ q) ^ ctx.a := by
      by_contra hge; push Not at hge
      have := (ctx.jMax_spec q (ctx.jMax q + 1)).mpr hge
      omega
    have hterm_eq : ∀ n : ℕ,
        ((2 : ℝ) ^ (-((n + (ctx.jMax q + 1) : ℕ) : ℤ))) ^ ctx.α0 =
        ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0 * ((2 : ℝ) ^ (-ctx.α0)) ^ n := by
      intro n
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        Real.mul_rpow (by positivity) (by positivity), mul_comm]
      congr 1
      rw [zpow_neg, zpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-ctx.α0)) n, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hsum_real : HasSum (fun n : ℕ ↦ ((2 : ℝ) ^ (-ctx.α0)) ^ n) C_geom :=
      hasSum_geometric_of_lt_one (by positivity) h2α0_lt1
    have hsum_scaled : HasSum (fun n : ℕ ↦
        Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
          ((2 : ℝ) ^ (-((n + (ctx.jMax q + 1) : ℕ) : ℤ))) ^ ctx.α0)
        (K_tail q * ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0) := by
      have h1 := hsum_real.mul_left (Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
        ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0)
      have h2 : (fun n : ℕ ↦ Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
          ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0 * ((2 : ℝ) ^ (-ctx.α0)) ^ n) =
        (fun n : ℕ ↦ Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
          ((2 : ℝ) ^ (-((n + (ctx.jMax q + 1) : ℕ) : ℤ))) ^ ctx.α0) := by
        funext n; rw [hterm_eq n]; ring
      rw [h2] at h1
      have h3 : Real.sqrt (ctx.M_ξ q * ctx.M_ν q) * Real.sqrt (K_sq q) *
          ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0 * C_geom =
          K_tail q * ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0 := by
        dsimp only [K_tail]; ring
      rwa [h3] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_scaled.summable,
      hsum_scaled.tsum_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hKtail_nn q))
    calc ((2 : ℝ) ^ (-((ctx.jMax q + 1 : ℕ) : ℤ))) ^ ctx.α0
        ≤ ((ctx.ℓ q) ^ ctx.a) ^ ctx.α0 :=
          Real.rpow_le_rpow (by positivity) hfirst_lt.le hα0_pos.le
      _ = (ctx.ℓ q) ^ (ctx.a * ctx.α0) := by rw [← Real.rpow_mul (ctx.hℓ_pos q).1.le]
  have hlint : ∫⁻ p, ENNReal.ofReal |ctx.bandJ q [] φ p| ∂(ctx.Λ q) ≤
      ENNReal.ofReal ((ctx.ℓ q) ^ c0) := by
    calc ∫⁻ p, ENNReal.ofReal |ctx.bandJ q [] φ p| ∂(ctx.Λ q)
        ≤ ∫⁻ p, (ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) +
            ∑' n : ℕ, ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|)
            ∂(ctx.Λ q) := lintegral_mono_ae hpt
      _ = ∫⁻ p, ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p) ∂(ctx.Λ q) +
            ∑' n : ℕ, ∫⁻ p, ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|
              ∂(ctx.Λ q) := by
          have htr_m : Measurable (fun p ↦ ENNReal.ofReal (ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p)) :=
            ENNReal.continuous_ofReal.measurable.comp (ctx.hTr.trace_measurable _ _ _)
          have hg_m : ∀ n : ℕ, AEMeasurable
              (fun p ↦ ENNReal.ofReal |dyadicBand ctx.part (n + (ctx.jMax q + 1)) (ctx.μ q) φ p|) (ctx.Λ q) :=
            fun n ↦ (ENNReal.continuous_ofReal.comp
              (continuous_abs.comp (hcont_band (n + (ctx.jMax q + 1))))).measurable.aemeasurable
          rw [lintegral_add_left htr_m, lintegral_tsum hg_m]
      _ ≤ ENNReal.ofReal (∫ p, ctx.hTr.trace (ctx.μ q) (ctx.ξ q) (ctx.ν q) p ∂(ctx.Λ q)) +
            ENNReal.ofReal (K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0)) := by
          refine add_le_add ?_ ((ENNReal.tsum_le_tsum fun n ↦ hg_l1 (n + (ctx.jMax q + 1))).trans hgeom)
          rw [ofReal_integral_eq_lintegral_ofReal htr_int
            (Eventually.of_forall fun p ↦ ctx.hTr.trace_nonneg _ _ _ p)]
      _ ≤ ENNReal.ofReal (C_tr * (ctx.ℓ q) ^ ctx.δ) +
            ENNReal.ofReal (K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0)) := by
          exact add_le_add (ENNReal.ofReal_le_ofReal htr_q) le_rfl
      _ = ENNReal.ofReal (C_tr * (ctx.ℓ q) ^ ctx.δ + K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0)) := by
          have h1nn : 0 ≤ C_tr * (ctx.ℓ q) ^ ctx.δ :=
            mul_nonneg hC_tr_pos.le (Real.rpow_pos_of_pos (ctx.hℓ_pos q).1 _).le
          have h2nn : 0 ≤ K_tail q * (ctx.ℓ q) ^ (ctx.a * ctx.α0) :=
            mul_nonneg (hKtail_nn q) (Real.rpow_pos_of_pos (ctx.hℓ_pos q).1 _).le
          rw [← ENNReal.ofReal_add h1nn h2nn]
      _ ≤ ENNReal.ofReal ((ctx.ℓ q) ^ c0) := ENNReal.ofReal_le_ofReal (by linarith)
  have hreal_eq := ofReal_integral_eq_lintegral_ofReal hband_int
    (Eventually.of_forall fun p ↦ abs_nonneg _)
  rw [← hreal_eq] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos (ctx.hℓ_pos q).1 c0).le).mp hlint

end Sec2Data
end SparseCovers
