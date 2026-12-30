-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Defs
public import SparseCovers.Sec1Cor
public import SparseCovers.Sec2Mollify
public import SparseCovers.Sec3Iterate
public import SparseCovers.Sec4Stop

/-!
# Statements of the main results

Contains all four numbered main results of *Affine sections of small lower box dimension and covers
at sparse scales*:
- **Corollary 1.1** (`corollary_1_1_ae`, `corollary_1_1_exceptional`)
- **Lemma 2.1** (`lemma_2_1`)
- **Theorem 3.1** (`theorem_3_1_ae`, `theorem_3_1_exceptional`)
- **Theorem 4.1** (`theorem_4_1_ae`, `theorem_4_1_exceptional`)

All external and adapted inputs (cited results from companion papers and Hong--Liang--Shen,
together with the own-paper arguments documented in `WHAT_TO_READ.md`) are passed explicitly as
typed input structures (`HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`,
`StoppingProjectionInputs`); zero custom axioms are used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- **Lemma 2.1 (Derivatives down to a finite scale).**
For varying measures `μ_q`, `dΛ_q = dξ_q dν_{q, A}` on a fixed bounded graph chart with subpower
masses and ball constants, all-scale ball exponents `(D_0, B_0)` (`α_0 > 0`), finite-scale dyadic
ball exponents `(D, B_out)` down to `ℓ_q^a` (`α > 0`), and trace integral `O(ℓ_q^δ)` (`δ > 0`),
for every smooth compactly supported probability density `ψ` on `ℝᵐ` and every `0 < β < α`,
there exists a fixed `0 < a' < a` such that simultaneously at all dyadic `ℓ_q^{a'} ≤ r ≤ 1`,
`∫ [ψ_r * (P_A)_# μ_q](u) dΛ_q(A, u) ≤ ℓ_q^{-o(1)} r^β`. -/
theorem lemma_2_1 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    {B_chart R_s R_o : ℝ} (hB_chart : 0 < B_chart) (hR_s : 0 < R_s) (hR_o : 0 < R_o)
    {ℓ : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hℓ_zero : Tendsto ℓ atTop (𝓝 0))
    {μ : ℕ → Measure (Z k m)} {ξ : ℕ → Measure (Mat k m)}
    {ν : ℕ → ProbabilityTheory.Kernel (Mat k m) (E m)}
    {M_μ C_μ0 C_μ M_ξ C_ξ M_ν C_ν0 C_ν : ℕ → ℝ}
    (h_nn : ∀ q, 0 ≤ M_μ q ∧ 0 ≤ C_μ0 q ∧ 0 ≤ C_μ q ∧ 0 ≤ M_ξ q ∧ 0 ≤ C_ξ q ∧
      0 ≤ M_ν q ∧ 0 ≤ C_ν0 q ∧ 0 ≤ C_ν q)
    (h_sub : IsSubpower ℓ M_μ ∧ IsSubpower ℓ C_μ0 ∧ IsSubpower ℓ C_μ ∧ IsSubpower ℓ M_ξ ∧
      IsSubpower ℓ C_ξ ∧ IsSubpower ℓ M_ν ∧ IsSubpower ℓ C_ν0 ∧ IsSubpower ℓ C_ν)
    {θ D_0 B_0 D B_out a δ : ℝ} (hθ0 : 0 ≤ θ) (hθk : θ < k)
    (ha : 0 < a) (hδ : 0 < δ)
    (hα0 : 0 < (D_0 + B_0 - θ) / 2 - (m : ℝ))
    (hα : 0 < (D + B_out - θ) / 2 - (m : ℝ))
    (h_supp : ∀ q, μ q (Metric.closedBall 0 R_s)ᶜ = 0 ∧ μ q univ ≤ ENNReal.ofReal (M_μ q) ∧
      ξ q (matBox k m B_chart)ᶜ = 0 ∧ ξ q univ ≤ ENNReal.ofReal (M_ξ q) ∧
      AllScaleBallBound (ξ q) ((m * k : ℝ) - θ) (C_ξ q) ∧
      (∀ᵐ A ∂(ξ q), ν q A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
        ν q A univ ≤ ENNReal.ofReal (M_ν q)))
    (h_all : ∀ q, AllScaleBallBound (μ q) D_0 (C_μ0 q) ∧
      ∀ᵐ A ∂(ξ q), AllScaleBallBound (ν q A) B_0 (C_ν0 q))
    (h_fin : ∀ q (j : ℕ), (ℓ q) ^ a ≤ (2 : ℝ) ^ (-(j : ℤ)) →
      BallBoundAt (μ q) D (C_μ q) ((2 : ℝ) ^ (-(j : ℤ))) ∧
      ∀ᵐ A ∂(ξ q), BallBoundAt (ν q A) B_out (C_ν q) ((2 : ℝ) ^ (-(j : ℤ))))
    (h_trace : ∃ C_tr > 0, ∀ᶠ q in atTop,
      ∫ p, hTr.trace (μ q) (ξ q) (ν q) p ∂(jointOutputMeasure (ξ q) (ν q)) ≤
        C_tr * (ℓ q) ^ δ)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < (D + B_out - θ) / 2 - (m : ℝ)) :
    ∃ a' : ℝ, 0 < a' ∧ a' < a ∧
      ∃ C_out : ℕ → ℝ, IsSubpower ℓ C_out ∧
        ∀ᶠ q in atTop, ∀ (j : ℕ), (ℓ q) ^ a' ≤ (2 : ℝ) ^ (-(j : ℤ)) →
          ∫ p, mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (μ q) p.1 p.2
            ∂(jointOutputMeasure (ξ q) (ν q))
            ≤ C_out q * ((2 : ℝ) ^ (-(j : ℤ))) ^ β :=
  lemma_2_1_of_data
    { hm, hk, part, hBand, hTr, B_chart, R_s, R_o, hB_chart, hR_s, hR_o,
      ℓ, hℓ_pos, hℓ_zero, μ, ξ, ν, M_μ, C_μ0, C_μ, M_ξ, C_ξ, M_ν, C_ν0, C_ν,
      h_nn, h_sub, θ, D_0, B_0, D, B_out, a, δ, hθ0, hθk, ha, hδ, hα0, hα,
      h_supp, h_all, h_fin, h_trace }
    hψ hβ0 hβα

/-- **Theorem 3.1 (a.e. direction bound for recurring-list covers).** -/
theorem theorem_3_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (coll : RecurrenceCollection τ) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (recurrenceSectionSet K τ coll V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  theorem_3_1_ae_proved hm hk part hBand hTr hSel hK hτ0 hτk coll

/-- **Theorem 3.1 (exceptional direction bound for recurring-list covers).** -/
theorem theorem_3_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (coll : RecurrenceCollection τ) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (recurrenceSectionSet K τ coll V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  theorem_3_1_exceptional_proved hm hk part hBand hTr hSel hK hτ0 hτk hmb hbP coll

/-- **Corollary 1.1 (a.e. direction bound for sections of lower box dimension at most `τ`).** -/
theorem corollary_1_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (lowerBoxSectionSet K τ V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  corollary_1_1_ae_of_theorem_3_1 hm hk hK hτ0 hτk
    (theorem_3_1_ae hm hk part hBand hTr hSel hK hτ0 hτk (singletonCollection τ))

/-- **Corollary 1.1 (exceptional direction bound for sections of lower box dimension at most `τ`).** -/
theorem corollary_1_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (lowerBoxSectionSet K τ V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  corollary_1_1_exceptional_of_theorem_3_1 hm hk hK hτ0 hτk hmb hbP
    (theorem_3_1_exceptional hm hk part hBand hTr hSel hK hτ0 hτk hmb hbP (singletonCollection τ))

/-- **Theorem 4.1 (a.e. direction bound for probability partial covers at sparse scales).** -/
theorem theorem_4_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (freqSectionSet K τ seqs V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  theorem_4_1_ae_proved hm hk part hBand hTr hSel hStop hK hτ0 hτk seqs hseqs

/-- **Theorem 4.1 (exceptional direction bound for probability partial covers at sparse scales).** -/
theorem theorem_4_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (freqSectionSet K τ seqs V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  theorem_4_1_exceptional_proved hm hk part hBand hTr hSel hStop hK hτ0 hτk hmb hbP seqs hseqs

end SparseCovers
