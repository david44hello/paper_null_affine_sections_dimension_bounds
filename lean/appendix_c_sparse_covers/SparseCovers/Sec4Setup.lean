-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Common

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 4 Setup: Uniform tolerance, small fiber dimension, parameters, and Borel source test

Proves the foundational ingredients of Section 4:
1. `freqSectionSet_uniform_tolerance`: mixture `ρ = ∑ 2^{-i} ρ_i` makes the starting tolerance
   uniform in `ρ`.
2. `dimH_le_tau_of_freqSectionSet`: `(4.1)` implies `dimH (sectionAt K V x) ≤ ENNReal.ofReal τ`
   (using Frostman's lemma from `PaperLib`).
3. `measurableSet_small_fiber_dim`: the set `𝒵` of `(A, x)` whose fiber in `K''` has Hausdorff
   dimension at most `τ` is Borel (`G_δ`).
4. `sec4_param_choice`: algebraic existence of `x_*, β, a, η, v` satisfying `(4.2)`.
5. `unsigned_comparison_of_even_mollifier`: unsigned product exponent `≥ s + m` a.e. derived
   from `hBand.even_mollifier_pairing` and `positive_cell_comparison`.
6. `borelSourceTest`: for a fixed spatial source `μ_src`, defines the Borel set `U_src` from
   pointwise `dyadicBand` sums and proves measurability, inclusion of the fixed violating set
   (via Portmanteau / weak compactness on compact fibers), and a.e. validity of the antecedent.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- Uniform-tolerance predicate at fixed `(σ, C, seq, a, j₀)` on a section `F`. -/
def HasUniformFreqCover {n : ℕ} (F : Set (E n)) (σ : ℝ) (C : ℕ) (seq : AvgSeq)
    (a : ℝ) (j₀ : ℕ) : Prop :=
  ∀ (ρ : Measure (E n)), IsProbabilityMeasure ρ → ρ Fᶜ = 0 →
    ∀ j ≥ j₀,
      ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ a) ≤
        Filter.liminf
          (fun d ↦ seq.lam d
            {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
          Filter.atTop

/-- Mixture argument (§4, first paragraph of proof): if `(4.1)` holds for every probability `ρ`
on `F` and every `a' > 1/4` with `ρ`-dependent starting tolerance, then for every `a > 1/4`
there is a single `j₀` valid uniformly for all probabilities `ρ` on `F`. -/
theorem freqSectionSet_uniform_tolerance {n : ℕ} {F : Set (E n)} {σ : ℝ} {C : ℕ}
    {seq : AvgSeq} {a : ℝ} (ha : (1 : ℝ) / 4 < a)
    (h : ∀ (ρ : Measure (E n)), IsProbabilityMeasure ρ → ρ Fᶜ = 0 →
      ∀ (a' : ℝ), (1 : ℝ) / 4 < a' →
        ∃ j₀ : ℕ, ∀ j ≥ j₀,
          ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ a') ≤
            Filter.liminf
              (fun d ↦ seq.lam d
                {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
              Filter.atTop) :
    ∃ j₀ : ℕ, HasUniformFreqCover F σ C seq a j₀ := by
  by_contra hfail
  unfold HasUniformFreqCover at hfail
  push Not at hfail
  set a' : ℝ := ((1 : ℝ) / 4 + a) / 2
  have ha' : (1 : ℝ) / 4 < a' := by dsimp [a']; linarith
  have ha'_lt : a' < a := by dsimp [a']; linarith
  have ha'_pos : 0 < a' := by linarith
  have hdiff_pos : 0 < a - a' := by linarith
  -- For each i : ℕ, choose J_i large enough that (i + 1) * a' ≤ J_i * (a - a').
  let J : ℕ → ℕ := fun i ↦ Nat.ceil (((i + 1 : ℕ) : ℝ) * a' / (a - a'))
  have hpick : ∀ i : ℕ, ∃ (ρ : Measure (E n)) (j : ℕ),
      IsProbabilityMeasure ρ ∧ ρ Fᶜ = 0 ∧ J i ≤ j ∧
      Filter.liminf
        (fun d ↦ seq.lam d
          {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
        Filter.atTop < ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ a) := fun i ↦ by
    obtain ⟨ρ, hprob, hcompl, j, hj, hlt⟩ := hfail (J i)
    exact ⟨ρ, j, hprob, hcompl, hj, hlt⟩
  choose ρs js hprob_s hcompl_s hJ_le hlt_s using hpick
  -- Form the mixture ρ = ∑' i, 2^{-(i+1)} • ρs i.
  let w : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)))
  let ρ : Measure (E n) := Measure.sum fun i ↦ w i • ρs i
  have hw_eq : ∀ i : ℕ, w i = ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) := fun i ↦ by
    simp only [w, zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1)),
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hw_sum : ∑' i : ℕ, w i = 1 := by
    simp_rw [hw_eq]
    have h1 : (∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) = (2 : ℝ≥0∞)⁻¹ * ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ i := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun i ↦ by rw [pow_succ']
    rw [h1, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
    have : ∀ i, w i * ρs i Set.univ = w i := fun i ↦ by
      haveI := hprob_s i; simp
    simp_rw [this]
    exact hw_sum⟩
  have hρ_compl : ρ Fᶜ = 0 := by
    let G : Set (E n) := ⋂ i : ℕ, toMeasurable (ρs i) Fᶜ
    have hG_meas : MeasurableSet G := MeasurableSet.iInter fun i ↦ measurableSet_toMeasurable _ _
    have hF_sub_G : Fᶜ ⊆ G := Set.subset_iInter fun i ↦ subset_toMeasurable _ _
    have hρG : ρ G = 0 := by
      simp only [ρ, Measure.sum_apply _ hG_meas, Measure.smul_apply, smul_eq_mul]
      refine ENNReal.tsum_eq_zero.mpr fun i ↦ ?_
      have h0 : ρs i G = 0 := by
        have hle : ρs i G ≤ ρs i (toMeasurable (ρs i) Fᶜ) := measure_mono (Set.iInter_subset _ i)
        rw [measure_toMeasurable, hcompl_s i] at hle
        exact le_antisymm hle zero_le
      rw [h0, mul_zero]
    exact measure_mono_null hF_sub_G hρG
  -- Apply hypothesis h to the mixture ρ with exponent a'.
  obtain ⟨j₀, hj₀⟩ := h ρ hρ_prob hρ_compl a' ha'
  -- Pick i = j₀, so js i + (i + 1) ≥ j₀.
  set i : ℕ := j₀
  have hge_j0 : j₀ ≤ js i + (i + 1) := by omega
  have hfreq_mix := hj₀ (js i + (i + 1)) hge_j0
  -- Compare missedProb for ρ vs ρs i: missedProb ρ ≥ w i * missedProb (ρs i).
  have hmissed_ge : ∀ N : ℕ, w i * missedProb F (ρs i) σ C N ≤ missedProb F ρ σ C N := fun N ↦ by
    unfold missedProb
    refine le_iInf fun m ↦ le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun hadm ↦ ?_
    calc w i * ⨅ (m' : ℕ) (c' : Fin m' → E n) (d' : Fin m' → ℝ)
            (_ : (∀ j, (2 : ℝ) ^ (-(C * N : ℤ)) ≤ d' j ∧ d' j ≤ (2 : ℝ) ^ (-(N : ℤ))) ∧
              (∑ j, (d' j) ^ σ) ≤ 1),
            ρs i (F \ ⋃ j, Metric.ball (c' j) (d' j / 2))
        ≤ w i * ρs i (F \ ⋃ j, Metric.ball (c j) (d j / 2)) := by
          gcongr
          exact iInf_le_of_le m (iInf_le_of_le c (iInf_le_of_le d (iInf_le _ hadm)))
      _ = (w i • ρs i) (F \ ⋃ j, Metric.ball (c j) (d j / 2)) := rfl
      _ ≤ ρ (F \ ⋃ j, Metric.ball (c j) (d j / 2)) :=
          Measure.le_iff'.mp (Measure.le_sum (fun j ↦ w j • ρs j) i) _
  -- Set inclusion: {missedProb ρ < 2^{-(js i + i + 1)}} ⊆ {missedProb (ρs i) < 2^{-js i}}.
  have hsub_N :
      {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ)))} ⊆
      {N : ℕ | 1 ≤ N ∧ missedProb F (ρs i) σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(js i : ℤ)))} := by
    rintro N ⟨hN1, hNlt⟩
    refine ⟨hN1, ?_⟩
    have hsplit : ENNReal.ofReal ((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ))) =
        w i * ENNReal.ofReal ((2 : ℝ) ^ (-(js i : ℤ))) := by
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)))]
      congr 1
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    have h1 : w i * missedProb F (ρs i) σ C N < w i * ENNReal.ofReal ((2 : ℝ) ^ (-(js i : ℤ))) :=
      lt_of_le_of_lt (hmissed_ge N) (hsplit ▸ hNlt)
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge zero_le) h1
  -- Monotonicity of liminf under set inclusion.
  have hlim_le :
      Filter.liminf
        (fun d ↦ seq.lam d
          {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ)))})
        Filter.atTop ≤
      Filter.liminf
        (fun d ↦ seq.lam d
          {N : ℕ | 1 ≤ N ∧ missedProb F (ρs i) σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(js i : ℤ)))})
        Filter.atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall fun d ↦ measure_mono hsub_N)
  -- Exponent comparison: (2^{-js i})^a ≤ (2^{-(js i + i + 1)})^{a'}.
  have hexp_le : (((2 : ℝ) ^ (-(js i : ℤ))) ^ a) ≤
      (((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ))) ^ a') := by
    rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_intCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hJ : (((i + 1 : ℕ) : ℝ) * a') / (a - a') ≤ (js i : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hJ_le i)
    have hmul : ((i + 1 : ℕ) : ℝ) * a' ≤ (js i : ℝ) * (a - a') :=
      (div_le_iff₀ hdiff_pos).mp hJ
    have h1 : (((js i + (i + 1) : ℕ) : ℤ) : ℝ) = (js i : ℝ) + ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((js i : ℤ) : ℝ) = (js i : ℝ) := by norm_cast
    rw [Int.cast_neg, Int.cast_neg, h1, h2]
    linarith
  have hcontr : ENNReal.ofReal (((2 : ℝ) ^ (-(js i : ℤ))) ^ a) <
      ENNReal.ofReal (((2 : ℝ) ^ (-(js i : ℤ))) ^ a) :=
    calc ENNReal.ofReal (((2 : ℝ) ^ (-(js i : ℤ))) ^ a)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ))) ^ a') :=
          ENNReal.ofReal_le_ofReal hexp_le
      _ ≤ Filter.liminf
            (fun d ↦ seq.lam d
              {N : ℕ | 1 ≤ N ∧ missedProb F ρ σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-((js i + (i + 1) : ℕ) : ℤ)))})
            Filter.atTop := hfreq_mix
      _ ≤ Filter.liminf
            (fun d ↦ seq.lam d
              {N : ℕ | 1 ≤ N ∧ missedProb F (ρs i) σ C N < ENNReal.ofReal ((2 : ℝ) ^ (-(js i : ℤ)))})
            Filter.atTop := hlim_le
      _ < ENNReal.ofReal (((2 : ℝ) ^ (-(js i : ℤ))) ^ a) := hlt_s i
  exact lt_irrefl _ hcontr

/-- Condition `(4.1)` on a compact section `F` implies `dimH F ≤ ENNReal.ofReal τ`
(via `exists_frostmanMeasure_of_isCompact` from `PaperLib`). -/
theorem dimH_le_tau_of_freq {n : ℕ} {F : Set (E n)} (hF : IsCompact F)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (h : ∀ (σ : ℚ), τ < (σ : ℝ) →
      ∃ (C : ℕ) (seq : AvgSeq), 2 ≤ C ∧
        ∀ (ρ : Measure (E n)), IsProbabilityMeasure ρ → ρ Fᶜ = 0 →
          ∀ (a : ℝ), (1 : ℝ) / 4 < a →
            ∃ j₀ : ℕ, ∀ j ≥ j₀,
              ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ a) ≤
                Filter.liminf
                  (fun d ↦ seq.lam d
                    {N : ℕ | 1 ≤ N ∧
                      missedProb F ρ (σ : ℝ) C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
                  Filter.atTop) :
    dimH F ≤ ENNReal.ofReal τ := by
  by_contra hgt
  push Not at hgt
  -- Pick rational σ > τ and real α > σ with ofReal α < dimH F.
  have hex_rat : ∃ (σ : ℚ) (α : ℝ), τ < (σ : ℝ) ∧ (σ : ℝ) < α ∧ ENNReal.ofReal α < dimH F := by
    by_cases htop : dimH F = ⊤
    · obtain ⟨σ, hτσ, _⟩ := exists_rat_btwn (lt_add_one τ)
      exact ⟨σ, (σ : ℝ) + 1, hτσ, lt_add_one _, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · set D : ℝ := (dimH F).toReal
      have hD_eq : ENNReal.ofReal D = dimH F := ENNReal.ofReal_toReal htop
      have hτD : τ < D := by
        rw [← hD_eq] at hgt
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hτ0 (by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hgt))).mp hgt
      obtain ⟨σ, hτσ, hσD⟩ := exists_rat_btwn hτD
      refine ⟨σ, ((σ : ℝ) + D) / 2, hτσ, by linarith, ?_⟩
      rw [← hD_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨σ, α, hτσ, hσα, hα_dim⟩ := hex_rat
  have hα0 : 0 ≤ α := by linarith
  have hHpos : 0 < μH[α] F := by
    by_contra h0
    have heq0 : μH[α] F = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hle : dimH F ≤ ENNReal.ofReal α :=
      dimH_le_of_hausdorffMeasure_ne_top (by rw [Real.coe_toNNReal α hα0, heq0]; exact ENNReal.zero_ne_top)
    exact not_lt_of_ge hle hα_dim
  -- Apply Compact Frostman's Lemma from PaperLib.
  obtain ⟨μ, C_F, hμ_fin, hμ_compl, hμ_pos, hFrost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_isCompact hα0 hF hHpos
  haveI : IsFiniteMeasure μ := hμ_fin
  have hμF_ne_top : μ F ≠ ⊤ := measure_ne_top μ F
  have hμ_univ : μ Set.univ = μ F := by
    have h1 := measure_add_measure_compl hF.measurableSet (μ := μ)
    rw [hμ_compl, add_zero] at h1
    exact h1.symm
  -- Normalize ρ = (μ F)⁻¹ • μ.
  let ρ : Measure (E n) := (μ F)⁻¹ • μ
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.smul_apply, smul_eq_mul, hμ_univ]
    exact ENNReal.inv_mul_cancel hμ_pos.ne' hμF_ne_top⟩
  have hρ_compl : ρ Fᶜ = 0 := by simp [ρ, hμ_compl]
  have hCF_ne_top : C_F ≠ ⊤ := hFrost.2.1
  set C' : ℝ := ((μ F)⁻¹ * C_F).toReal
  have hC'_nn : 0 ≤ C' := ENNReal.toReal_nonneg
  have hC'_eq : ENNReal.ofReal C' = (μ F)⁻¹ * C_F :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμ_pos.ne') hCF_ne_top)
  have hρ_ball : ∀ (x : E n) (r : ℝ), 0 < r → ρ (Metric.ball x r) ≤ ENNReal.ofReal (C' * r ^ α) := by
    intro x r hr
    have h1 : Metric.ball x r ⊆ Metric.closedEBall x (ENNReal.ofReal r) := by
      intro y hy
      rw [Metric.mem_closedEBall, edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hy).le
    calc ρ (Metric.ball x r)
        ≤ ρ (Metric.closedEBall x (ENNReal.ofReal r)) := measure_mono h1
      _ = (μ F)⁻¹ * μ (Metric.closedEBall x (ENNReal.ofReal r)) := rfl
      _ ≤ (μ F)⁻¹ * (C_F * (ENNReal.ofReal r) ^ α) := by
          gcongr; exact hFrost.2.2 x (ENNReal.ofReal r) le_top
      _ = ((μ F)⁻¹ * C_F) * ENNReal.ofReal (r ^ α) := by
          rw [mul_assoc, ENNReal.ofReal_rpow_of_pos hr]
      _ = ENNReal.ofReal (C' * r ^ α) := by
          rw [← hC'_eq, ENNReal.ofReal_mul hC'_nn]
  -- Get (C, seq) from h for σ, and apply with ρ and a = 1/2.
  obtain ⟨C, seq, hC, hseq⟩ := h σ hτσ
  obtain ⟨j₀, hj₀⟩ := hseq ρ hρ_prob hρ_compl ((1 : ℝ) / 2) (by norm_num)
  -- Choose L large enough that C' * (2^{-L})^(α - σ) ≤ 1/2.
  have hdiff_pos : 0 < α - (σ : ℝ) := by linarith
  have htend0 : Tendsto (fun N : ℕ ↦ C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (-(α - (σ : ℝ)))) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have heq : (fun N : ℕ ↦ C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ))) =
        fun N ↦ C' * ((2 : ℝ) ^ (-(α - (σ : ℝ)))) ^ N := by
      funext N
      congr 1
      rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul h1
  obtain ⟨L, hL⟩ := (htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  -- For every N ≥ L, missedProb F ρ σ C N ≥ 1/2.
  have hmissed_ge : ∀ N ≥ L, ENNReal.ofReal ((1 : ℝ) / 2) ≤ missedProb F ρ (σ : ℝ) C N := by
    intro N hNL
    unfold missedProb
    refine le_iInf fun m ↦ le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun hadm ↦ ?_
    have hcov_le : ρ (⋃ i : Fin m, Metric.ball (c i) (d i / 2)) ≤ ENNReal.ofReal ((1 : ℝ) / 2) := by
      have h1 : ρ (⋃ i : Fin m, Metric.ball (c i) (d i / 2)) ≤
          ∑ i : Fin m, ρ (Metric.ball (c i) (d i / 2)) := measure_iUnion_fintype_le _ _
      have h2 : ∑ i : Fin m, ρ (Metric.ball (c i) (d i / 2)) ≤
          ∑ i : Fin m, ENNReal.ofReal (C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdi_pos : 0 < d i := lt_of_lt_of_le (by positivity) (hadm.1 i).1
        have hdi_le : d i ≤ (2 : ℝ) ^ (-(N : ℤ)) := (hadm.1 i).2
        refine (hρ_ball (c i) (d i / 2) (by positivity)).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hhalf : (d i / 2) ^ α ≤ (d i) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα0
        have hsplit : (d i) ^ α = (d i) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ) := by
          rw [← Real.rpow_add hdi_pos]; ring_nf
        have hpow_le : (d i) ^ (α - (σ : ℝ)) ≤ ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) :=
          Real.rpow_le_rpow hdi_pos.le hdi_le hdiff_pos.le
        calc C' * (d i / 2) ^ α
            ≤ C' * (d i) ^ α := by gcongr
          _ = C' * ((d i) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ)) := by rw [hsplit]
          _ ≤ C' * (((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ)) := by gcongr
          _ = C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ) := by ring
      have h3 : ∑ i : Fin m, ENNReal.ofReal (C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * (d i) ^ (σ : ℝ)) =
          ENNReal.ofReal (C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * ∑ i : Fin m, (d i) ^ (σ : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by
          have hdi_pos : 0 < d i := lt_of_lt_of_le (by positivity) (hadm.1 i).1
          positivity), ← Finset.mul_sum]
      calc ρ (⋃ i : Fin m, Metric.ball (c i) (d i / 2))
          ≤ ENNReal.ofReal (C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * ∑ i : Fin m, (d i) ^ (σ : ℝ)) :=
            h1.trans (h2.trans h3.le)
        _ ≤ ENNReal.ofReal (C' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (α - (σ : ℝ)) * 1) := by
            gcongr; exact hadm.2
        _ ≤ ENNReal.ofReal ((1 : ℝ) / 2) := by
            rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hL N hNL).le
    have hρF : ρ F = 1 := by
      have h1 := measure_add_measure_compl hF.measurableSet (μ := ρ)
      rw [hρ_compl, add_zero, measure_univ] at h1
      exact h1
    have hadd : ρ F ≤ ρ (F \ ⋃ i : Fin m, Metric.ball (c i) (d i / 2)) +
        ρ (⋃ i : Fin m, Metric.ball (c i) (d i / 2)) := by
      calc ρ F ≤ ρ ((F \ ⋃ i : Fin m, Metric.ball (c i) (d i / 2)) ∪
              ⋃ i : Fin m, Metric.ball (c i) (d i / 2)) := measure_mono (fun x hx ↦ by
                by_cases hmem : x ∈ ⋃ i : Fin m, Metric.ball (c i) (d i / 2)
                · exact Or.inr hmem
                · exact Or.inl ⟨hx, hmem⟩)
        _ ≤ _ := measure_union_le _ _
    rw [hρF] at hadd
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) + ENNReal.ofReal ((1 : ℝ) / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hle2 : ENNReal.ofReal ((1 : ℝ) / 2) + ENNReal.ofReal ((1 : ℝ) / 2) ≤
        ρ (F \ ⋃ i : Fin m, Metric.ball (c i) (d i / 2)) + ENNReal.ofReal ((1 : ℝ) / 2) :=
      h1eq ▸ hadd.trans (add_le_add_right hcov_le _)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle2
  -- Now take j = max j₀ 2, so 2^{-j} ≤ 1/4 < 1/2.
  set j : ℕ := max j₀ 2
  have hfreq_j := hj₀ j (le_max_left _ _)
  have hsub_Icc :
      {N : ℕ | 1 ≤ N ∧ missedProb F ρ (σ : ℝ) C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))} ⊆
      Set.Icc 1 L := by
    rintro N ⟨hN1, hNlt⟩
    refine ⟨hN1, ?_⟩
    by_contra hgtL
    push Not at hgtL
    have hge := hmissed_ge N hgtL.le
    have h2j_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ (1 : ℝ) / 2 := by
      have hj1 : (1 : ℤ) ≤ (j : ℤ) := by omega
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (j : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1
      rw [zpow_neg]
      calc ((2 : ℝ) ^ (j : ℤ))⁻¹ ≤ ((2 : ℝ) ^ (1 : ℤ))⁻¹ :=
            inv_anti₀ (by positivity) h2
        _ = (1 : ℝ) / 2 := by norm_num
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h2j_le) (lt_of_le_of_lt hge hNlt)
  have hlim0 : Filter.liminf
      (fun d ↦ seq.lam d
        {N : ℕ | 1 ≤ N ∧ missedProb F ρ (σ : ℝ) C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
      Filter.atTop = 0 := by
    refine le_antisymm ?_ zero_le
    calc Filter.liminf
          (fun d ↦ seq.lam d
            {N : ℕ | 1 ≤ N ∧ missedProb F ρ (σ : ℝ) C N < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
          Filter.atTop
        ≤ Filter.liminf (fun d ↦ seq.lam d (Set.Icc 1 L)) Filter.atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall fun d ↦ measure_mono hsub_Icc)
      _ = 0 := (seq.vanish L).liminf_eq
  rw [hlim0] at hfreq_j
  have hpos_lhs : (0 : ℝ≥0∞) < ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ ((1 : ℝ) / 2)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact not_lt_of_ge hfreq_j hpos_lhs

/-- Helper: if `K` is compact in `Z k m` and `U` is open in `Z k m`, then
`{p : Mat k m × Z k m | {x' ∈ K | PA p.1 x' = PA p.1 p.2} ⊆ U}` is open. -/
private theorem isOpen_fiber_subset_of_isCompact {k m : ℕ} {K U : Set (Z k m)}
    (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {p : Mat k m × Z k m | {x' ∈ K | PA p.1 x' = PA p.1 p.2} ⊆ U} := by
  rw [← isClosed_compl_iff]
  have hKU_compact : IsCompact (K \ U) := hK.diff hU
  haveI : CompactSpace ↥(K \ U) := isCompact_iff_compactSpace.mp hKU_compact
  let S_prod : Set ((Mat k m × Z k m) × ↥(K \ U)) :=
    {q | PA q.1.1 (q.2 : Z k m) = PA q.1.1 q.1.2}
  have hS_closed : IsClosed S_prod :=
    isClosed_eq
      (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
      (continuous_PA.comp continuous_fst)
  have hcompl : {p : Mat k m × Z k m | {x' ∈ K | PA p.1 x' = PA p.1 p.2} ⊆ U}ᶜ =
      Prod.fst '' S_prod := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.subset_def, Set.mem_image,
      Set.mem_diff, S_prod, not_forall]
    constructor
    · rintro ⟨x', ⟨hx'K, hPA⟩, hx'U⟩
      exact ⟨(p, ⟨x', hx'K, hx'U⟩), hPA, rfl⟩
    · rintro ⟨⟨p', ⟨x', hx'K, hx'U⟩⟩, hPA, rfl⟩
      exact ⟨x', ⟨hx'K, hPA⟩, hx'U⟩
  rw [hcompl]
  exact isClosedMap_fst_of_compactSpace _ hS_closed

private def smallFiberCoverOpen {k m : ℕ} (K'' : Set (Z k m)) (τ : ℝ) (n mδ : ℕ) :
    Set (Mat k m × Z k m) :=
  ⋃ (r : ℕ) (c : Fin r → Z k m) (d : Fin r → ℝ)
    (_ : (∀ i, 0 < d i ∧ d i < 1 / ((mδ : ℝ) + 1)) ∧
      (∑ i, (d i) ^ (τ + 1 / ((n : ℝ) + 1))) < 1 / ((mδ : ℝ) + 1)),
    {p : Mat k m × Z k m | {x' ∈ K'' | PA p.1 x' = PA p.1 p.2} ⊆ ⋃ i, Metric.ball (c i) (d i / 2)}

private theorem isOpen_smallFiberCoverOpen {k m : ℕ} {K'' : Set (Z k m)} (hK'' : IsCompact K'')
    (τ : ℝ) (n mδ : ℕ) :
    IsOpen (smallFiberCoverOpen K'' τ n mδ) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_fiber_subset_of_isCompact hK'' (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)

/-- The relation `𝒵 = {(A, x) | dimH {x' ∈ K'' | PA A x' = PA A x} ≤ ENNReal.ofReal τ}` is
Borel measurable (`G_δ`) when `K''` is compact. -/
theorem measurableSet_small_fiber_dim {k m : ℕ} {K'' : Set (Z k m)} (hK'' : IsCompact K'')
    {τ : ℝ} (hτ0 : 0 ≤ τ) :
    MeasurableSet {p : Mat k m × Z k m |
      dimH {x' ∈ K'' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal τ} := by
  have hset_eq : {p : Mat k m × Z k m | dimH {x' ∈ K'' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal τ} =
      ⋂ n : ℕ, ⋂ mδ : ℕ, smallFiberCoverOpen K'' τ n mδ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    set Fp : Set (Z k m) := {x' ∈ K'' | PA p.1 x' = PA p.1 p.2}
    constructor
    · intro hdim n mδ
      set s : ℝ := τ + 1 / ((n : ℝ) + 1)
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hτ_lt_s : ENNReal.ofReal τ < ENNReal.ofReal s :=
        (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr
          (by dsimp [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hH0 : μH[s] Fp = 0 := by
        have hlt : dimH Fp < (s.toNNReal : ℝ≥0∞) := lt_of_le_of_lt hdim hτ_lt_s
        rw [← Real.coe_toNNReal s hs_pos.le]
        exact hausdorffMeasure_of_dimH_lt hlt
      set ε : ℝ := 1 / ((mδ : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      set δ₀ : ℝ≥0∞ := ENNReal.ofReal (ε / 8)
      have hδ₀_pos : 0 < δ₀ := ENNReal.ofReal_pos.mpr (by positivity)
      have hinf_eq0 : (⨅ (t : ℕ → Set (Z k m)) (_ : Fp ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ δ₀),
          ∑' j, Metric.ediam (t j) ^ s) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← hH0, Measure.hausdorffMeasure_apply]
        refine le_iSup₂_of_le δ₀ hδ₀_pos ?_
        refine le_iInf fun t ↦ le_iInf fun hcov ↦ le_iInf fun hdiam ↦ ?_
        refine iInf_le_of_le t (iInf_le_of_le hcov (iInf_le_of_le hdiam (tsum_le_tsum fun j ↦ ?_)))
        by_cases hj : (t j).Nonempty
        · exact le_iSup (fun _ : (t j).Nonempty ↦ Metric.ediam (t j) ^ s) hj
        · rw [Set.not_nonempty_iff_eq_empty.mp hj, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs_pos]
          exact zero_le
      set target : ℝ := ε / (2 * (4 : ℝ) ^ s)
      have htarget_pos : 0 < target := by positivity
      have hlt : (⨅ (t : ℕ → Set (Z k m)) (_ : Fp ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ δ₀),
          ∑' j, Metric.ediam (t j) ^ s) < ENNReal.ofReal target := by
        rw [hinf_eq0]; exact ENNReal.ofReal_pos.mpr htarget_pos
      simp only [iInf_lt_iff] at hlt
      obtain ⟨t, hcov_t, hdiam_t, hsum_lt⟩ := hlt
      let ηj : ℕ → ℝ := fun j ↦
        min (ε / 4) ((ε / (4 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) ^ (1 / s))
      have hηj_pos : ∀ j, 0 < ηj j := fun j ↦ lt_min (by positivity) (by positivity)
      have hηj_pow : ∀ j, (2 : ℝ) ^ s * (ηj j) ^ s ≤ (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) := fun j ↦ by
        have h1 : (ηj j) ^ s ≤ ε / (4 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) := by
          calc (ηj j) ^ s
              ≤ ((ε / (4 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) ^ (1 / s)) ^ s :=
                Real.rpow_le_rpow (hηj_pos j).le (min_le_right _ _) hs_pos.le
            _ = ε / (4 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        calc (2 : ℝ) ^ s * (ηj j) ^ s
            ≤ (2 : ℝ) ^ s * (ε / (4 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) := by gcongr
          _ = (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) := by field_simp [h2s_pos.ne']
      classical
      let dseq : ℕ → ℝ := fun j ↦ 2 * (Metric.ediam (t j)).toReal + ηj j
      let cseq : ℕ → Z k m := fun j ↦ if h : (t j).Nonempty then h.some else 0
      have hdseq_pos : ∀ j, 0 < dseq j := fun j ↦ by
        dsimp [dseq]; linarith [ENNReal.toReal_nonneg (a := Metric.ediam (t j)), hηj_pos j]
      have hdseq_lt : ∀ j, dseq j < ε := fun j ↦ by
        have h1 : (Metric.ediam (t j)).toReal ≤ ε / 8 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam_t j)
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have h2 : ηj j ≤ ε / 4 := min_le_left _ _
        dsimp [dseq]
        linarith
      have ht_sub : ∀ j, t j ⊆ Metric.ball (cseq j) (dseq j / 2) := by
        intro j x hx
        have hne : (t j).Nonempty := ⟨x, hx⟩
        have hc_mem : cseq j ∈ t j := by simp only [cseq, dif_pos hne]; exact hne.some_mem
        rw [Metric.mem_ball]
        have hdist : dist x (cseq j) ≤ (Metric.ediam (t j)).toReal := by
          have h1 : edist x (cseq j) ≤ Metric.ediam (t j) := Metric.edist_le_ediam_of_mem hx hc_mem
          have hne_top : Metric.ediam (t j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam_t j)
          rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hne_top h1
        dsimp [dseq]
        linarith [hηj_pos j]
      have hFp_compact : IsCompact Fp :=
        hK''.inter_right (isClosed_eq (continuous_PA.comp (continuous_const.prodMk continuous_id)) continuous_const)
      have hFp_cov : Fp ⊆ ⋃ j : ℕ, Metric.ball (cseq j) (dseq j / 2) :=
        hcov_t.trans (Set.iUnion_mono ht_sub)
      obtain ⟨S, hS_cov⟩ := hFp_compact.elim_finite_subcover
        (fun j ↦ Metric.ball (cseq j) (dseq j / 2)) (fun _ ↦ Metric.isOpen_ball) hFp_cov
      have hsum_S : ∑ j ∈ S, (dseq j) ^ s < ε := by
        have hterm : ∀ j, (dseq j) ^ s ≤
            (4 : ℝ) ^ s * ((Metric.ediam (t j)).toReal) ^ s + (2 : ℝ) ^ s * (ηj j) ^ s := fun j ↦ by
          have ha_nn : 0 ≤ 2 * (Metric.ediam (t j)).toReal := by positivity
          have hb_nn : 0 ≤ ηj j := (hηj_pos j).le
          have hmax : dseq j ≤ 2 * max (2 * (Metric.ediam (t j)).toReal) (ηj j) := by
            dsimp [dseq]; linarith [le_max_left (2 * (Metric.ediam (t j)).toReal) (ηj j),
              le_max_right (2 * (Metric.ediam (t j)).toReal) (ηj j)]
          calc (dseq j) ^ s
              ≤ (2 * max (2 * (Metric.ediam (t j)).toReal) (ηj j)) ^ s :=
                Real.rpow_le_rpow (hdseq_pos j).le hmax hs_pos.le
            _ = (2 : ℝ) ^ s * (max (2 * (Metric.ediam (t j)).toReal) (ηj j)) ^ s :=
                Real.mul_rpow (by norm_num) (le_trans ha_nn (le_max_left _ _))
            _ ≤ (2 : ℝ) ^ s * ((2 * (Metric.ediam (t j)).toReal) ^ s + (ηj j) ^ s) := by
                gcongr
                rcases le_total (2 * (Metric.ediam (t j)).toReal) (ηj j) with hle | hle
                · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha_nn s]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb_nn s]
            _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ s * ((Metric.ediam (t j)).toReal) ^ s) + (2 : ℝ) ^ s * (ηj j) ^ s := by
                rw [Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg]; ring
            _ = (4 : ℝ) ^ s * ((Metric.ediam (t j)).toReal) ^ s + (2 : ℝ) ^ s * (ηj j) ^ s := by
                have h4 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by
                  rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
                rw [← mul_assoc, h4]
        have hpart1 : ∑ j ∈ S, ((Metric.ediam (t j)).toReal) ^ s < target := by
          have hS_enn : ∑ j ∈ S, Metric.ediam (t j) ^ s < ENNReal.ofReal target :=
            lt_of_le_of_lt (ENNReal.sum_le_tsum S) hsum_lt
          have hS_eq : ∑ j ∈ S, Metric.ediam (t j) ^ s =
              ENNReal.ofReal (∑ j ∈ S, ((Metric.ediam (t j)).toReal) ^ s) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg s)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hne_top : Metric.ediam (t j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam_t j)
            rw [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs_pos.le,
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          rw [hS_eq] at hS_enn
          exact (ENNReal.ofReal_lt_ofReal_iff htarget_pos).mp hS_enn
        have hpart2 : ∑ j ∈ S, (2 : ℝ) ^ s * (ηj j) ^ s ≤ ε / 4 := by
          have hgeom : Summable (fun j : ℕ ↦ (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) := by
            have heq : (fun j : ℕ ↦ (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) =
                fun j ↦ (ε / 8) * ((1 : ℝ) / 2) ^ j := by
              funext j
              rw [show (-(j + 1 : ℤ)) = -(1 : ℤ) + -(j : ℤ) by ring, zpow_add₀ (by norm_num),
                zpow_neg, zpow_one, zpow_neg, zpow_natCast, ← inv_pow]
              ring
            rw [heq]
            exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have htsum_val : ∑' j : ℕ, (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) = ε / 4 := by
            have heq : (fun j : ℕ ↦ (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ)))) =
                fun j ↦ (ε / 8) * ((1 : ℝ) / 2) ^ j := by
              funext j
              rw [show (-(j + 1 : ℤ)) = -(1 : ℤ) + -(j : ℤ) by ring, zpow_add₀ (by norm_num),
                zpow_neg, zpow_one, zpow_neg, zpow_natCast, ← inv_pow]
              ring
            rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
          calc ∑ j ∈ S, (2 : ℝ) ^ s * (ηj j) ^ s
              ≤ ∑ j ∈ S, (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) :=
                Finset.sum_le_sum fun j _ ↦ hηj_pow j
            _ ≤ ∑' j : ℕ, (ε / 4) * ((2 : ℝ) ^ (-(j + 1 : ℤ))) :=
                hgeom.sum_le_tsum S (fun j _ ↦ by positivity)
            _ = ε / 4 := htsum_val
        calc ∑ j ∈ S, (dseq j) ^ s
            ≤ ∑ j ∈ S, ((4 : ℝ) ^ s * ((Metric.ediam (t j)).toReal) ^ s + (2 : ℝ) ^ s * (ηj j) ^ s) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (4 : ℝ) ^ s * (∑ j ∈ S, ((Metric.ediam (t j)).toReal) ^ s) +
              ∑ j ∈ S, (2 : ℝ) ^ s * (ηj j) ^ s := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ < (4 : ℝ) ^ s * target + ε / 4 := by
              have h4pos : (0 : ℝ) < (4 : ℝ) ^ s := by positivity
              nlinarith
          _ = ε / 2 + ε / 4 := by
              dsimp [target]
              have h4pos : (0 : ℝ) < (4 : ℝ) ^ s := by positivity
              field_simp [h4pos.ne']
          _ < ε := by linarith
      let eS : Fin S.card ≃ S := S.equivFin.symm
      unfold smallFiberCoverOpen
      refine Set.mem_iUnion.mpr ⟨S.card, Set.mem_iUnion.mpr ⟨fun i ↦ cseq (eS i).1,
        Set.mem_iUnion.mpr ⟨fun i ↦ dseq (eS i).1, Set.mem_iUnion.mpr ⟨⟨fun i ↦ ⟨hdseq_pos _, hdseq_lt _⟩, ?_⟩, ?_⟩⟩⟩⟩
      · have heq : ∑ i : Fin S.card, (dseq (eS i).1) ^ s = ∑ j ∈ S, (dseq j) ^ s := by
          rw [← Finset.sum_coe_sort S (fun j ↦ (dseq j) ^ s)]
          exact Equiv.sum_comp eS (fun j : S ↦ (dseq j.1) ^ s)
        rw [heq]; exact hsum_S
      · intro x hx
        obtain ⟨j, hjS, hxj⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
        refine Set.mem_iUnion.mpr ⟨eS.symm ⟨j, hjS⟩, ?_⟩
        simpa [Equiv.apply_symm_apply] using hxj
    · intro hmem
      have hle_all : ∀ n : ℕ, dimH Fp ≤ ENNReal.ofReal (τ + 1 / ((n : ℝ) + 1)) := by
        intro n
        set s : ℝ := τ + 1 / ((n : ℝ) + 1)
        have hs_pos : 0 < s := by dsimp [s]; positivity
        have hH0 : μH[s] Fp = 0 := by
          rw [Measure.hausdorffMeasure_apply]
          refine iSup₂_eq_bot.mpr fun δ hδ ↦ ?_
          suffices hle_eps : ∀ mδ : ℕ, ENNReal.ofReal (1 / ((mδ : ℝ) + 1)) ≤ δ →
              (⨅ (t : ℕ → Set (Z k m)) (_ : Fp ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ δ),
                ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ s) ≤ ENNReal.ofReal (1 / ((mδ : ℝ) + 1)) by
            refine le_antisymm ?_ bot_le
            change _ ≤ (0 : ℝ≥0∞)
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
            rw [zero_add]
            have hmin : (0 : ℝ≥0∞) < min δ (ε : ℝ≥0∞) := lt_min hδ (ENNReal.coe_pos.mpr hε)
            have htend : Tendsto (fun mδ : ℕ ↦ ENNReal.ofReal (1 / ((mδ : ℝ) + 1))) atTop (𝓝 0) := by
              have h0 : Tendsto (fun mδ : ℕ ↦ (1 : ℝ) / ((mδ : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h1 : Tendsto (fun mδ : ℕ ↦ ENNReal.ofReal (1 / ((mδ : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal 0)) :=
                (ENNReal.continuous_ofReal.tendsto 0).comp h0
              rwa [ENNReal.ofReal_zero] at h1
            obtain ⟨mδ, hmδ⟩ := (htend.eventually (gt_mem_nhds hmin)).exists
            exact (hle_eps mδ (le_trans hmδ.le (min_le_left _ _))).trans
              (le_trans hmδ.le (min_le_right _ _))
          intro mδ hmδ
          have hp := hmem n mδ
          simp only [smallFiberCoverOpen, Set.mem_iUnion] at hp
          obtain ⟨r, c, d, ⟨hd_bd, hd_sum⟩, hcov⟩ := hp
          let t : ℕ → Set (Z k m) := fun j ↦
            if hj : j < r then Metric.ball (c ⟨j, hj⟩) (d ⟨j, hj⟩ / 2) else ∅
          have ht_cov : Fp ⊆ ⋃ j : ℕ, t j := by
            intro x hx
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
            refine Set.mem_iUnion.mpr ⟨i.1, ?_⟩
            simpa only [t, dif_pos i.2, Fin.eta] using hi
          have ht_diam : ∀ j : ℕ, Metric.ediam (t j) ≤ δ := by
            intro j
            by_cases hj : j < r
            · simp only [t, dif_pos hj]
              have h1 : Metric.ediam (Metric.ball (c ⟨j, hj⟩) (d ⟨j, hj⟩ / 2)) ≤
                  ENNReal.ofReal (d ⟨j, hj⟩) := by
                calc Metric.ediam (Metric.ball (c ⟨j, hj⟩) (d ⟨j, hj⟩ / 2))
                    ≤ 2 * ENNReal.ofReal (d ⟨j, hj⟩ / 2) := Metric.ediam_ball_le
                  _ = ENNReal.ofReal (d ⟨j, hj⟩) := by
                      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
              exact h1.trans ((ENNReal.ofReal_le_ofReal (hd_bd ⟨j, hj⟩).2.le).trans hmδ)
            · simp [t, dif_neg hj]
          refine iInf_le_of_le t (iInf_le_of_le ht_cov (iInf_le_of_le ht_diam ?_))
          have htsum_le : (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ s) ≤
              ∑' j : ℕ, Metric.ediam (t j) ^ s :=
            tsum_le_tsum fun j ↦ iSup_le fun _ ↦ le_rfl
          refine htsum_le.trans ?_
          have htsum : ∑' j : ℕ, Metric.ediam (t j) ^ s =
              ∑ i : Fin r, Metric.ediam (Metric.ball (c i) (d i / 2)) ^ s := by
            rw [tsum_eq_sum (s := Finset.range r) (fun j hj ↦ by
              have hge : ¬ j < r := by simpa [Finset.mem_range] using hj
              simp [t, dif_neg hge, ENNReal.zero_rpow_of_pos hs_pos])]
            rw [Finset.sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [t, dif_pos i.2]
          rw [htsum]
          calc ∑ i : Fin r, Metric.ediam (Metric.ball (c i) (d i / 2)) ^ s
              ≤ ∑ i : Fin r, ENNReal.ofReal (d i) ^ s := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 : Metric.ediam (Metric.ball (c i) (d i / 2)) ≤ ENNReal.ofReal (d i) := by
                  calc Metric.ediam (Metric.ball (c i) (d i / 2))
                      ≤ 2 * ENNReal.ofReal (d i / 2) := Metric.ediam_ball_le
                    _ = ENNReal.ofReal (d i) := by
                        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
                exact ENNReal.rpow_le_rpow h1 hs_pos.le
            _ = ∑ i : Fin r, ENNReal.ofReal ((d i) ^ s) := by
                refine Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_pos (hd_bd i).1
            _ = ENNReal.ofReal (∑ i : Fin r, (d i) ^ s) :=
                (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hd_bd i).1.le s).symm
            _ ≤ ENNReal.ofReal (1 / ((mδ : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hd_sum.le
        exact dimH_le_of_hausdorffMeasure_ne_top (by rw [Real.coe_toNNReal s hs_pos.le, hH0]; exact ENNReal.zero_ne_top)
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (τ + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal τ)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      exact ge_of_tendsto htend (Eventually.of_forall hle_all)
  rw [hset_eq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun mδ ↦
    (isOpen_smallFiberCoverOpen hK'' τ n mδ).measurableSet

/-- Parameter arithmetic for Section 4 (`(4.2)` and following inequalities). -/
theorem sec4_param_choice {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {τ θ s d_0 d_plus : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hθ0 : 0 ≤ θ) (hθk : θ < k)
    (hτs : (m : ℝ) + τ < s) (hd0 : d_0 < d_plus) (hdplus : d_plus < 2 * s - (m : ℝ) - θ)
    (hsθ : (m : ℝ) + θ < s) :
    let h := s - (m : ℝ) - θ
    let γ := s - ((m : ℝ) + d_plus + θ) / 2
    let q := ⌊τ⌋₊ + 1
    let z := max 0 (τ - θ)
    let x_star := z * ((q : ℝ) - τ) / (2 * ((q : ℝ) - τ) + z)
    0 < h ∧ 0 < γ ∧ (q : ℝ) ≤ (k : ℝ) ∧ 0 ≤ x_star ∧ x_star < 1 ∧ 2 * x_star < h ∧
    z * max 0 ((m : ℝ) + (q : ℝ) - s - x_star) < 2 * ((q : ℝ) - τ) * (x_star + γ) ∧
    ∃ (β a η : ℝ),
      let v := a * (β + η) + η
      2 * x_star < β ∧ β < min 2 h ∧
      (1 : ℝ) / 4 < a ∧ a < (1 : ℝ) / 2 ∧
      0 < η ∧ v < 2 ∧ x_star < β - 2 * v - η := by
  intro h γ q z x_star
  have hh : 0 < h := by dsimp [h]; linarith
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hq_nat : q ≤ k := by
    have hfl : ⌊τ⌋₊ < k := (Nat.floor_lt hτ0).mpr hτk
    exact hfl
  have hq_le : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_nat
  have hq_sub_pos : 0 < (q : ℝ) - τ := by
    have h1 : τ < (⌊τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one τ
    have h2 : (q : ℝ) = (⌊τ⌋₊ : ℝ) + 1 := by simp [q]
    linarith
  have hq_sub_le : (q : ℝ) - τ ≤ 1 := by
    have h1 : (⌊τ⌋₊ : ℝ) ≤ τ := Nat.floor_le hτ0
    have h2 : (q : ℝ) = (⌊τ⌋₊ : ℝ) + 1 := by simp [q]
    linarith
  have hz_nn : 0 ≤ z := le_max_left _ _
  have hz_lt_h : z < h := by
    dsimp [z, h]
    exact max_lt hh (by linarith)
  have hden_pos : 0 < 2 * ((q : ℝ) - τ) + z := by linarith
  have hx_nn : 0 ≤ x_star := div_nonneg (mul_nonneg hz_nn hq_sub_pos.le) hden_pos.le
  have hx_lt_one : x_star < 1 := by
    rw [show x_star = z * ((q : ℝ) - τ) / (2 * ((q : ℝ) - τ) + z) from rfl, div_lt_one hden_pos]
    nlinarith
  have h2x_lt_h : 2 * x_star < h := by
    have hle_z : 2 * x_star ≤ z := by
      have heq : 2 * x_star = z * (2 * ((q : ℝ) - τ)) / (2 * ((q : ℝ) - τ) + z) := by
        dsimp [x_star]; ring
      rw [heq, div_le_iff₀ hden_pos]
      nlinarith
    exact lt_of_le_of_lt hle_z hz_lt_h
  have hstop_ineq : z * max 0 ((m : ℝ) + (q : ℝ) - s - x_star) < 2 * ((q : ℝ) - τ) * (x_star + γ) := by
    have hx_id : 2 * ((q : ℝ) - τ) * x_star = z * (((q : ℝ) - τ) - x_star) := by
      have hmul : x_star * (2 * ((q : ℝ) - τ) + z) = z * ((q : ℝ) - τ) :=
        div_mul_cancel₀ _ hden_pos.ne'
      linarith
    rcases le_or_gt ((m : ℝ) + (q : ℝ) - s - x_star) 0 with hle | hgt
    · rw [max_eq_left hle, mul_zero]
      nlinarith
    · rw [max_eq_right hgt.le]
      have hlt1 : (m : ℝ) + (q : ℝ) - s - x_star < ((q : ℝ) - τ) - x_star := by linarith
      have hle2 : z * ((m : ℝ) + (q : ℝ) - s - x_star) ≤ z * (((q : ℝ) - τ) - x_star) :=
        mul_le_mul_of_nonneg_left hlt1.le hz_nn
      nlinarith
  refine ⟨hh, hγ, hq_le, hx_nn, hx_lt_one, h2x_lt_h, hstop_ineq, ?_⟩
  have h2x_lt_min : 2 * x_star < min 2 h := lt_min (by linarith) h2x_lt_h
  let β : ℝ := (2 * x_star + min 2 h) / 2
  have hβ_low : 2 * x_star < β := by dsimp [β]; linarith
  have hβ_high : β < min 2 h := by dsimp [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt2 : β < 2 := lt_of_lt_of_le hβ_high (min_le_left _ _)
  let δ : ℝ := β / 2 - x_star
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let a : ℝ := (1 : ℝ) / 4 + min ((1 : ℝ) / 8) (δ / (4 * β))
  have ha_low : (1 : ℝ) / 4 < a := by
    dsimp [a]
    have : 0 < min ((1 : ℝ) / 8) (δ / (4 * β)) := lt_min (by norm_num) (by positivity)
    linarith
  have ha_high : a < (1 : ℝ) / 2 := by
    dsimp [a]
    have : min ((1 : ℝ) / 8) (δ / (4 * β)) ≤ (1 : ℝ) / 8 := min_le_left _ _
    linarith
  have ha_gap : 2 * (a - (1 : ℝ) / 4) * β ≤ δ / 2 := by
    have h1 : a - (1 : ℝ) / 4 ≤ δ / (4 * β) := by dsimp [a]; linarith [min_le_right ((1 : ℝ) / 8) (δ / (4 * β))]
    calc 2 * (a - (1 : ℝ) / 4) * β
        ≤ 2 * (δ / (4 * β)) * β := by nlinarith
      _ = δ / 2 := by field_simp [hβ_pos.ne']; ring
  have hβ_2aβ : x_star + δ / 2 ≤ β - 2 * a * β := by
    dsimp [δ] at ha_gap ⊢
    linarith
  let η : ℝ := min ((1 : ℝ) / 4) (δ / (8 * (2 * a + 3)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ (1 : ℝ) / 4 := min_le_left _ _
  have hη_le2 : η ≤ δ / (8 * (2 * a + 3)) := min_le_right _ _
  refine ⟨β, a, η, hβ_low, hβ_high, ha_low, ha_high, hη_pos, ?_, ?_⟩
  · -- v = a * (β + η) + η < 2
    nlinarith
  · -- x_star < β - 2 * (a * (β + η) + η) - η
    have h3 : (2 * a + 3) * η ≤ δ / 8 := by
      have hpos : 0 < 2 * a + 3 := by linarith
      calc (2 * a + 3) * η
          ≤ (2 * a + 3) * (δ / (8 * (2 * a + 3))) := by gcongr
        _ = δ / 8 := by field_simp [hpos.ne']
    linarith

/-- Unsigned product comparison (*Affine sections of small Hausdorff or packing dimension* Lemma 2.1 consequence) derived directly from
`hBand.even_mollifier_pairing` and `positive_cell_comparison`. -/
theorem unsigned_comparison_of_even_mollifier {k m : ℕ}
    (part : RadialDyadicPartition m) (hBand : HigherBandInputs k m part)
    {B_chart R_s R_o θ s d_plus : ℝ} (hB : 0 < B_chart) (hRs : 0 < R_s) (hRo : 0 < R_o)
    (hθ0 : 0 ≤ θ) (hθk : θ < k) (hγ : 0 < s - ((m : ℝ) + d_plus + θ) / 2)
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {M_tot C_ξ C_σ C_μ C_ν : ℝ}
    (hM : 0 ≤ M_tot) (hCξ : 0 ≤ C_ξ) (hCσ : 0 ≤ C_σ) (hCμ : 0 ≤ C_μ) (hCν : 0 ≤ C_ν)
    (hξ_supp : ξ (matBox k m B_chart)ᶜ = 0)
    (hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ)
    (hΓ_fin : jointSpatialMeasure ξ σ univ ≤ ENNReal.ofReal M_tot)
    (hσ_supp : ∀ᵐ A ∂ξ, σ A (Metric.closedBall 0 R_s)ᶜ = 0 ∧
      AllScaleBallBound (σ A) s C_σ)
    (hμ_ball : AllScaleBallBound (ξ.bind σ) s C_μ)
    (hν_supp : ∀ᵐ A ∂ξ, pushPAKernel σ A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus) C_ν) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ p ∂(jointSpatialMeasure ξ σ), ∀ᶠ j in atTop,
      ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
        ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε) := by
  -- Establish finiteness of ξ, μ := ξ.bind σ, Λ := jointOutputMeasure ξ (pushPAKernel σ), and σ A.
  have hξ_fin : IsFiniteMeasure ξ := by
    -- Cover matBox k m B_chart by finitely many balls of radius 1 using AllScaleBallBound ξ!
    have hbox_compact : IsCompact (matBox k m B_chart) := by
      have heq : matBox k m B_chart = Set.pi Set.univ fun _ : Fin m ↦
          Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-B_chart) B_chart := by
        ext A; constructor
        · intro hA i _ j _; exact abs_le.mp (hA i j)
        · intro hA i j; exact abs_le.mpr (hA i (Set.mem_univ i) j (Set.mem_univ j))
      rw [heq]
      exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨S, hS_cov⟩ := hbox_compact.elim_finite_subcover
      (fun A : Mat k m ↦ Metric.ball A 1) (fun _ ↦ Metric.isOpen_ball)
      (fun A _ ↦ Set.mem_iUnion.mpr ⟨A, Metric.mem_ball_self zero_lt_one⟩)
    refine ⟨?_⟩
    have huniv : ξ Set.univ = ξ (matBox k m B_chart) := by
      have h1 := measure_add_measure_compl hbox_compact.measurableSet (μ := ξ)
      rw [hξ_supp, add_zero] at h1; exact h1.symm
    rw [huniv]
    have hle : ξ (matBox k m B_chart) ≤ ∑ A ∈ S, ξ (Metric.closedBall A 1) :=
      (measure_mono (hS_cov.trans (Set.iUnion₂_mono fun A _ ↦ Metric.ball_subset_closedBall))).trans
        (measure_biUnion_finset_le _ _)
    refine lt_of_le_of_lt hle ?_
    refine ENNReal.sum_lt_top.mpr fun A _ ↦ ?_
    exact lt_of_le_of_lt (hξ_ball 1 zero_lt_one le_rfl A) ENNReal.ofReal_lt_top
  have hΓ_isFin : IsFiniteMeasure (jointSpatialMeasure ξ σ) :=
    ⟨lt_of_le_of_lt hΓ_fin ENNReal.ofReal_lt_top⟩
  have hμ_mass : (ξ.bind σ) Set.univ ≤ ENNReal.ofReal M_tot := by
    have heq : (ξ.bind σ) Set.univ = jointSpatialMeasure ξ σ Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ),
        jointSpatialMeasure_apply ξ σ MeasurableSet.univ]
      rfl
    exact heq.symm ▸ hΓ_fin
  have hμ_fin : IsFiniteMeasure (ξ.bind σ) :=
    ⟨lt_of_le_of_lt hμ_mass ENNReal.ofReal_lt_top⟩
  have hΛ_mass : jointOutputMeasure ξ (pushPAKernel σ) Set.univ ≤ ENNReal.ofReal M_tot := by
    rw [jointOutputMeasure_eq_map_jointSpatialMeasure,
      Measure.map_apply (measurable_fst.prodMk continuous_PA.measurable) MeasurableSet.univ]
    exact hΓ_fin
  have hΛ_fin : IsFiniteMeasure (jointOutputMeasure ξ (pushPAKernel σ)) :=
    ⟨lt_of_le_of_lt hΛ_mass ENNReal.ofReal_lt_top⟩
  have hμ_supp : (ξ.bind σ) (Metric.closedBall 0 R_s)ᶜ = 0 := by
    rw [Measure.bind_apply Metric.isClosed_closedBall.measurableSet.compl
      (ProbabilityTheory.Kernel.aemeasurable σ)]
    exact lintegral_eq_zero_iff' (σ.measurable_coe Metric.isClosed_closedBall.measurableSet.compl).aemeasurable
      |>.mpr (hσ_supp.mono fun A hA ↦ hA.1)
  have hσ_fin_ae : ∀ᵐ A ∂ξ, IsFiniteMeasure (σ A) := by
    have h1 : ∫⁻ A, σ A Set.univ ∂ξ < ⊤ := by
      have heq : ∫⁻ A, σ A Set.univ ∂ξ = (ξ.bind σ) Set.univ :=
        (Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ)).symm
      rw [heq]; exact measure_lt_top _ _
    exact (ae_lt_top (σ.measurable_coe MeasurableSet.univ) h1.ne).mono fun A hA ↦ ⟨hA⟩
  -- Obtain ψ, C_cmp from positive_cell_comparison, and C_pair from hBand.even_mollifier_pairing.
  obtain ⟨ψ, C_cmp, hψ, hψ_even, hCcmp_pos, hcmp⟩ := positive_cell_comparison (k := k) (m := m) hB
  obtain ⟨C_pair, hCpair_pos, hpair⟩ :=
    hBand.even_mollifier_pairing B_chart R_s R_o hB hRs hRo ψ hψ hψ_even θ hθ0 hθk
  -- Geometric series upper bound C_sum independent of j.
  set γ : ℝ := s - ((m : ℝ) + d_plus + θ) / 2
  have hgeom_sum : Summable (fun l : ℕ ↦ ((2 : ℝ) ^ (-γ)) ^ l) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set G_sum : ℝ := ∑' l : ℕ, ((2 : ℝ) ^ (-γ)) ^ l
  have hG_nn : 0 ≤ G_sum := tsum_nonneg fun l ↦ by positivity
  set K_pair : ℝ := C_pair * Real.sqrt (C_ξ * M_tot * M_tot) * Real.sqrt (C_μ * C_ν) * G_sum
  have hKpair_nn : 0 ≤ K_pair := by positivity
  -- At every dyadic scale j, ∫⁻ q_j * p_j dΓ ≤ ofReal (C_cmp * C_σ * K_pair * (2^{-j})^{s+m}).
  have hint_bound : ∀ j : ℕ,
      ∫⁻ p, (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
          pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
          ∂(jointSpatialMeasure ξ σ)
        ≤ ENNReal.ofReal (C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ))) := by
    intro j
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    have h2j_le1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hcmp_j := hcmp j (ξ.bind σ) ξ σ s C_σ hCσ hμ_fin hξ_fin hξ_supp
      ((hσ_fin_ae.and hσ_supp).mono fun A ⟨hfin, _, hball⟩ ↦ ⟨hfin, hball _ h2j_pos h2j_le1⟩)
    -- Apply even_mollifier_pairing to bound ∫⁻ mollifyProj ψ r μ dΛ ≤ ofReal K_pair.
    let Q_l : ℕ → ℝ := fun l ↦ C_μ * ((2 : ℝ) ^ (-(l : ℤ))) ^ s
    let P_l : ℕ → ℝ := fun l ↦ C_ν * ((2 : ℝ) ^ (-(l : ℤ))) ^ (s + (m : ℝ) - d_plus)
    have hpair_j := (hpair (ξ.bind σ) ξ (pushPAKernel σ) M_tot M_tot C_ξ Q_l P_l (fun _ ↦ 0)
      hM hM hCξ (fun l ↦ ⟨by positivity, by positivity⟩) hμ_supp hμ_mass
      (fun l x ↦ hμ_ball _ (by positivity) (by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) x)
      hξ_supp hξ_ball hΛ_mass
      (hν_supp.mono fun A ⟨hsuppA, hballA⟩ ↦ ⟨hsuppA, fun l u ↦
        hballA _ (by positivity) (by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) u⟩)
      j).1
    -- Bound the tsum in hpair_j by ofReal K_pair.
    have htsum_le : ∑' l : ℕ, ENNReal.ofReal (C_pair * Real.sqrt (C_ξ * M_tot * M_tot) *
          ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(m : ℝ) - θ / 2) * Real.sqrt (Q_l l * P_l l)) ≤
        ENNReal.ofReal K_pair := by
      have hterm_eq : ∀ l : ℕ,
          C_pair * Real.sqrt (C_ξ * M_tot * M_tot) *
            ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(m : ℝ) - θ / 2) * Real.sqrt (Q_l l * P_l l) =
          (C_pair * Real.sqrt (C_ξ * M_tot * M_tot) * Real.sqrt (C_μ * C_ν)) *
            ((2 : ℝ) ^ (-γ)) ^ l := fun l ↦ by
        have h2l : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
        have hsqrt_QP : Real.sqrt (Q_l l * P_l l) =
            Real.sqrt (C_μ * C_ν) * ((2 : ℝ) ^ (-(l : ℤ))) ^ ((2 * s + (m : ℝ) - d_plus) / 2) := by
          have h1 : Q_l l * P_l l = (C_μ * C_ν) * ((2 : ℝ) ^ (-(l : ℤ))) ^ (2 * s + (m : ℝ) - d_plus) := by
            dsimp [Q_l, P_l]
            rw [show 2 * s + (m : ℝ) - d_plus = s + (s + (m : ℝ) - d_plus) by ring,
              Real.rpow_add h2l]
            ring
          rw [h1, Real.sqrt_mul (mul_nonneg hCμ hCν)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2l.le]
          congr 1; ring
        rw [hsqrt_QP]
        have hpow : ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(m : ℝ) - θ / 2) *
            ((2 : ℝ) ^ (-(l : ℤ))) ^ ((2 * s + (m : ℝ) - d_plus) / 2) =
            ((2 : ℝ) ^ (-γ)) ^ l := by
          rw [← Real.rpow_add h2l]
          have hexp : -(m : ℝ) - θ / 2 + (2 * s + (m : ℝ) - d_plus) / 2 = γ := by dsimp [γ]; ring
          rw [hexp, ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        calc C_pair * Real.sqrt (C_ξ * M_tot * M_tot) *
              ((2 : ℝ) ^ (-(l : ℤ))) ^ (-(m : ℝ) - θ / 2) *
              (Real.sqrt (C_μ * C_ν) * ((2 : ℝ) ^ (-(l : ℤ))) ^ ((2 * s + (m : ℝ) - d_plus) / 2))
            = (C_pair * Real.sqrt (C_ξ * M_tot * M_tot) * Real.sqrt (C_μ * C_ν)) *
              (((2 : ℝ) ^ (-(l : ℤ))) ^ (-(m : ℝ) - θ / 2) *
                ((2 : ℝ) ^ (-(l : ℤ))) ^ ((2 * s + (m : ℝ) - d_plus) / 2)) := by ring
          _ = _ := by rw [hpow]
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) (hgeom_sum.mul_left _),
        tsum_mul_left]
    -- Show ∫⁻ mollifyProj = ofReal (∫ mollifyProj) since mollifyProj is continuous, nonnegative, bounded.
    have hmoll_nn : ∀ q : Mat k m × E m, 0 ≤ mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2 := by
      intro q
      refine integral_nonneg fun x ↦ mul_nonneg (by positivity) (hψ.2.2.1 _)
    obtain ⟨Mψ, hMψ⟩ := hψ.2.1.isCompact.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    have hψ_bd : ∀ v : E m, ψ v ≤ max Mψ 0 := fun v ↦ by
      by_cases hv : v ∈ tsupport ψ
      · exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMψ v hv)).trans (le_max_left _ _)
      · have h0 : ψ v = 0 := image_eq_zero_of_notMem_tsupport hv
        rw [h0]; exact le_max_right _ _
    have hmoll_le : ∀ q : Mat k m × E m,
        mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2 ≤
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0 * ((ξ.bind σ) Set.univ).toReal := by
      intro q
      have h1 : ∀ x : Z k m, dilate m ψ ((2 : ℝ) ^ (-(j : ℤ))) (q.2 - PA q.1 x) ≤
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0 := fun x ↦
        mul_le_mul_of_nonneg_left (hψ_bd _) (by positivity)
      have hint_f : Integrable (fun x : Z k m ↦ dilate m ψ ((2 : ℝ) ^ (-(j : ℤ))) (q.2 - PA q.1 x)) (ξ.bind σ) := by
        refine Integrable.mono' (integrable_const (((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0)) ?_ ?_
        · unfold dilate
          exact ((hψ.1.continuous.comp ((continuous_const.sub
            (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul
              (((2 : ℝ) ^ (-(j : ℤ)))⁻¹ : ℝ))).const_mul _).aestronglyMeasurable
        · refine Eventually.of_forall fun x ↦ ?_
          unfold dilate
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hψ.2.2.1 _))]
          exact h1 x
      calc mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2
          ≤ ∫ _x : Z k m, ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0 ∂(ξ.bind σ) :=
            integral_mono hint_f (integrable_const _) h1
        _ = ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0 * ((ξ.bind σ) Set.univ).toReal := by
            simp [integral_const, Measure.real, smul_eq_mul, mul_comm]
    letI : FirstCountableTopology (Mat k m) := inferInstanceAs (FirstCountableTopology (Fin m → Fin k → ℝ))
    have hmoll_cont : Continuous (fun q : Mat k m × E m ↦
        mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2) := by
      refine continuous_of_dominated
        (bound := fun _ ↦ ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0) ?_ ?_ (integrable_const _) ?_
      · intro q
        unfold dilate
        exact ((hψ.1.continuous.comp ((continuous_const.sub
          (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul
            (((2 : ℝ) ^ (-(j : ℤ)))⁻¹ : ℝ))).const_mul _).aestronglyMeasurable
      · intro q
        refine Eventually.of_forall fun x ↦ ?_
        unfold dilate
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hψ.2.2.1 _))]
        exact mul_le_mul_of_nonneg_left (hψ_bd _) (by positivity)
      · refine Eventually.of_forall fun x ↦ ?_
        unfold dilate
        exact (hψ.1.continuous.comp ((continuous_snd.sub
          (continuous_PA.comp (continuous_fst.prodMk continuous_const))).const_smul
            (((2 : ℝ) ^ (-(j : ℤ)))⁻¹ : ℝ))).const_mul _
    have hmoll_int : Integrable (fun q : Mat k m × E m ↦
        mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2)
        (jointOutputMeasure ξ (pushPAKernel σ)) := by
      refine Integrable.mono' (integrable_const (((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * max Mψ 0 *
          ((ξ.bind σ) Set.univ).toReal)) hmoll_cont.aestronglyMeasurable ?_
      refine Eventually.of_forall fun q ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hmoll_nn q)]
      exact hmoll_le q
    have hlint_eq : ∫⁻ q, ENNReal.ofReal (mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2)
          ∂(jointOutputMeasure ξ (pushPAKernel σ)) =
        ENNReal.ofReal (∫ q, mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2
          ∂(jointOutputMeasure ξ (pushPAKernel σ))) :=
      (ofReal_integral_eq_lintegral_ofReal hmoll_int (Eventually.of_forall hmoll_nn)).symm
    have hpair_le : ENNReal.ofReal (∫ q, mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2
        ∂(jointOutputMeasure ξ (pushPAKernel σ))) ≤ ENNReal.ofReal K_pair :=
      hpair_j.trans htsum_le
    calc ∫⁻ p, (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
            ∂(jointSpatialMeasure ξ σ)
        ≤ ENNReal.ofReal (C_cmp * C_σ * ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ))) *
            ∫⁻ q, ENNReal.ofReal (mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ξ.bind σ) q.1 q.2)
              ∂(jointOutputMeasure ξ (pushPAKernel σ)) := hcmp_j
      _ ≤ ENNReal.ofReal (C_cmp * C_σ * ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ))) *
            ENNReal.ofReal K_pair := by
          rw [hlint_eq]; exact mul_le_mul_of_nonneg_left hpair_le zero_le
      _ = ENNReal.ofReal (C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Now apply Markov + Borel-Cantelli for any ε > 0!
  intro ε hε
  let E_bad : ℕ → Set (Mat k m × Z k m) := fun j ↦
    {p | ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε) <
      ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
        ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal}
  have hsum_bad : ∑' j : ℕ, jointSpatialMeasure ξ σ (E_bad j) ≠ ⊤ := by
    have hmarkov : ∀ j : ℕ,
        jointSpatialMeasure ξ σ (E_bad j) ≤
          ENNReal.ofReal (C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-ε)) ^ j) := by
      intro j
      set thr : ℝ := ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε)
      have hthr_pos : 0 < thr := by positivity
      have hle_ind : ENNReal.ofReal thr * jointSpatialMeasure ξ σ (E_bad j) ≤
          ∫⁻ p, (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
            ∂(jointSpatialMeasure ξ σ) := by
        have hsub : E_bad j ⊆ {p | ENNReal.ofReal thr ≤
            (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
              pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))} := by
          intro p hp
          have h1 : ENNReal.ofReal thr ≤ ENNReal.ofReal
              (((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
                ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal) :=
            ENNReal.ofReal_le_ofReal hp.le
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
          exact h1.trans (mul_le_mul ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le zero_le zero_le)
        calc ENNReal.ofReal thr * jointSpatialMeasure ξ σ (E_bad j)
            ≤ ENNReal.ofReal thr * jointSpatialMeasure ξ σ {p | ENNReal.ofReal thr ≤
                (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
                  pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))} :=
              mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
          _ ≤ ∫⁻ p, (ξ.bind σ) (spatialCube j (spatialCell j p.2)) *
                pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
                ∂(jointSpatialMeasure ξ σ) := by
              refine mul_meas_ge_le_lintegral ?_ _
              have hm1 : Measurable (fun p : Mat k m × Z k m ↦ (ξ.bind σ) (spatialCube j (spatialCell j p.2))) :=
                ((measurable_of_countable fun q ↦ (ξ.bind σ) (spatialCube j q)).comp
                  (measurable_spatialCell j)).comp measurable_snd
              have hm2 : Measurable (fun p : Mat k m × Z k m ↦
                  pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))) := by
                have heq : (fun p : Mat k m × Z k m ↦
                    pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))) =
                    fun p ↦ ⨆ s : Finset (Fin m → ℤ), ∑ q ∈ s,
                      ({p' : Mat k m × Z k m | outputCell j (PA p'.1 p'.2) = q}).indicator
                        (fun p' ↦ pushPAKernel σ p'.1 (outputCube j q)) p := by
                  funext p
                  rw [← ENNReal.tsum_eq_iSup_sum]
                  rw [tsum_eq_single (outputCell j (PA p.1 p.2))]
                  · simp
                  · intro q hq; simp [Ne.symm hq]
                rw [heq]
                refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun q _ ↦ ?_
                exact (((pushPAKernel σ).measurable_coe (measurableSet_outputCube j q)).comp measurable_fst).indicator
                  (measurableSet_eq_fun ((measurable_outputCell j).comp continuous_PA.measurable) measurable_const)
              exact hm1.mul hm2
      have hprod : ENNReal.ofReal thr * jointSpatialMeasure ξ σ (E_bad j) ≤
          ENNReal.ofReal thr * ENNReal.ofReal (C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-ε)) ^ j) := by
        refine hle_ind.trans ((hint_bound j).trans ?_)
        rw [← ENNReal.ofReal_mul hthr_pos.le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h2j : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
        have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε) * ((2 : ℝ) ^ (-ε)) ^ j =
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ)) := by
          have h2 : ((2 : ℝ) ^ (-ε)) ^ j = ((2 : ℝ) ^ (-(j : ℤ))) ^ ε := by
            rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
          rw [h2, ← Real.rpow_add h2j]; ring_nf
        dsimp [thr]
        calc C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ))
            = C_cmp * C_σ * K_pair * (((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε) * ((2 : ℝ) ^ (-ε)) ^ j) := by
              rw [hpow]
          _ = ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε) * (C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-ε)) ^ j) := by ring
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hthr_pos).ne' ENNReal.ofReal_ne_top).mp hprod
    have hgeom : Summable (fun j : ℕ ↦ C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-ε)) ^ j) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
    have hle : ∑' j : ℕ, jointSpatialMeasure ξ σ (E_bad j) ≤
        ENNReal.ofReal (∑' j : ℕ, C_cmp * C_σ * K_pair * ((2 : ℝ) ^ (-ε)) ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hgeom]
      exact ENNReal.tsum_le_tsum hmarkov
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_eventually_notMem hsum_bad] with p hp
  exact hp.mono fun j hj ↦ not_lt.mp hj

/-- Dimensional cube-cover cost constant `C₁ = 4^{k+m} * 2^{k+1}` used for `E_N` in §4. -/
def sec4CubeCostConst (k m : ℕ) : ℝ :=
  (4 : ℝ) ^ (k + m) * (2 : ℝ) ^ (k + 1)

/-- Pointwise band-sum trace `T_raw(μ, p)` (independent of `(ξ, ν)`). -/
def rawTrace {k m : ℕ} (part : RadialDyadicPartition m) (μ : Measure (Z k m))
    (p : Mat k m × E m) : ℝ :=
  ∑' j : ℕ, dyadicBand part j μ (fun _ ↦ 1) p

/-- Pointwise band-sum cube trace `T_{Q, raw}(μ, p)` (independent of `(ξ, ν)`). -/
def rawCubeTrace {k m : ℕ} (part : RadialDyadicPartition m) (μ : Measure (Z k m))
    (jQ : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) (p : Mat k m × E m) : ℝ :=
  ∑' j : ℕ, dyadicBand part j (μ.restrict (spatialCube jQ q)) (fun _ ↦ 1) p

/-- Admissible finite pairwise-disjoint cube collections at level `N` (sides in `[2^{-CN}, 2^{-N}]`,
each cube's closure meeting `K''`, `σ`-cost at most `sec4CubeCostConst k m`). -/
def IsAdmissibleCubeColl {k m : ℕ} (K'' : Set (Z k m)) (σ : ℝ) (C N : ℕ)
    (coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ)))) : Prop :=
  (∀ c ∈ coll, N ≤ c.1 ∧ c.1 ≤ C * N ∧ (K'' ∩ closure (spatialCube c.1 c.2)).Nonempty) ∧
  (∀ c₁ ∈ coll, ∀ c₂ ∈ coll, c₁ ≠ c₂ →
    Disjoint (spatialCube c₁.1 c₁.2) (spatialCube c₂.1 c₂.2)) ∧
  (∑ c ∈ coll, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ) ≤ sec4CubeCostConst k m

/-- Antecedent of the Borel source test at `(A, x)` for a fixed spatial source `μ_src` on `K''`. -/
def SourceTestAntecedent {k m : ℕ} (part : RadialDyadicPartition m) (K'' : Set (Z k m))
    (μ_src : Measure (Z k m)) (p : Mat k m × Z k m) : Prop :=
  let q : Mat k m × E m := (p.1, PA p.1 p.2)
  Summable (fun j : ℕ ↦ dyadicBand part j μ_src (fun _ ↦ 1) q) ∧
  0 ≤ rawTrace part μ_src q ∧
  (∀ jQ qc, Summable (fun j : ℕ ↦ dyadicBand part j (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) q) ∧
    0 ≤ rawCubeTrace part μ_src jQ qc q) ∧
  (∀ jQ qc, PA p.1 p.2 ∉ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc)) →
    rawCubeTrace part μ_src jQ qc q = 0) ∧
  (∀ jQ, ∑' qc, rawCubeTrace part μ_src jQ qc q = rawTrace part μ_src q) ∧
  (∀ jQ qc (ch : Finset ((Fin k → ℤ) × (Fin m → ℤ))),
    spatialCube jQ qc = (⋃ q' ∈ ch, spatialCube (jQ + 1) q') →
    rawCubeTrace part μ_src jQ qc q = ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' q)

/-- Residual trace `E_N(μ_src, A, u) = T - sup_{coll admissible} ∑_{c ∈ coll} T_c`. -/
def residualTrace {k m : ℕ} (part : RadialDyadicPartition m) (K'' : Set (Z k m))
    (μ_src : Measure (Z k m)) (σ : ℝ) (C N : ℕ) (p : Mat k m × E m) : ℝ :=
  rawTrace part μ_src p -
    sSup {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
      IsAdmissibleCubeColl K'' σ C N coll ∧
      v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 p}

/-- The Borel source-test set `U_src` of §4 ("The test for a fixed spatial source"). -/
def borelSourceTest {k m : ℕ} (part : RadialDyadicPartition m) (K'' : Set (Z k m))
    (μ_src : Measure (Z k m)) (σ : ℝ) (C : ℕ) (seq : AvgSeq) (a δ : ℝ) :
    Set (Mat k m × Z k m) :=
  {p | SourceTestAntecedent part K'' μ_src p →
    0 < rawTrace part μ_src (p.1, PA p.1 p.2) →
    ENNReal.ofReal (δ ^ a) ≤
      Filter.liminf
        (fun d ↦ seq.lam d {N : ℕ | 1 ≤ N ∧
          residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
            δ * rawTrace part μ_src (p.1, PA p.1 p.2)})
        Filter.atTop}

/-- Helper: `{x | Summable (fun n ↦ f n x)}` is Borel measurable for real-valued measurable `f`. -/
private theorem measurableSet_summable_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x : α | Summable (fun n ↦ f n x)} := by
  have hiff : {x : α | Summable (fun n ↦ f n x)} =
      ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ n ∈ Finset.range N, |f n x| ≤ (M : ℝ)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    rw [← summable_abs_iff]
    constructor
    · intro hsum
      refine ⟨Nat.ceil (∑' n : ℕ, |f n x|), fun N ↦ ?_⟩
      exact (hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)).trans (Nat.le_ceil _)
    · rintro ⟨M, hM⟩
      exact summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hM
  rw [hiff]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
  have hsum_meas : Measurable (fun x : α ↦ ∑ n ∈ Finset.range N, |f n x|) :=
    Finset.measurable_sum _ fun n _ ↦ (hf n).abs
  exact measurableSet_le hsum_meas measurable_const

/-- Helper: `x ↦ ∑' n, f n x` is Borel measurable for real-valued measurable `f`. -/
private theorem measurable_tsum_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x : α ↦ ∑' n : ℕ, f n x) := by
  let S : Set α := {x : α | Summable (fun n ↦ f n x)}
  have hS : MeasurableSet S := measurableSet_summable_real hf
  let g : ℕ → α → ℝ := fun N x ↦
    S.indicator (fun y ↦ ∑ n ∈ Finset.range N, f n y) x
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦
    (Finset.measurable_sum _ fun n _ ↦ hf n).indicator hS
  have htend : ∀ x : α, Tendsto (fun N ↦ g N x) atTop (𝓝 (∑' n : ℕ, f n x)) := by
    intro x
    by_cases hx : x ∈ S
    · simp only [g, Set.indicator_of_mem hx]
      exact hx.hasSum.tendsto_sum_nat
    · simp only [g, Set.indicator_of_notMem hx, tsum_eq_zero_of_not_summable hx]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr htend)

/-- Helper: `x ↦ ∑' i : ι, f i x` is Borel measurable for countable `ι` and measurable `f`. -/
private theorem measurable_tsum_real_countable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : α ↦ ∑' i : ι, f i x) := by
  classical
  haveI : Encodable ι := Encodable.ofCountable ι
  let g : ℕ → α → ℝ := fun n x ↦
    match Encodable.decode₂ ι n with
    | some i => f i x
    | none => 0
  have hg : ∀ n, Measurable (g n) := fun n ↦ by
    dsimp only [g]
    cases Encodable.decode₂ ι n with
    | none => exact measurable_const
    | some i => exact hf i
  have heq : (fun x : α ↦ ∑' i : ι, f i x) = fun x ↦ ∑' n : ℕ, g n x := by
    funext x
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun i : Function.support (f · x) ↦ Encodable.encode i.1) ?_ ?_ ?_
    · intro a b h; exact Subtype.ext (Encodable.encode_injective h)
    · intro n hn
      simp only [Function.mem_support, g] at hn
      cases hdec : Encodable.decode₂ ι n with
      | none => rw [hdec] at hn; exact absurd rfl hn
      | some i =>
        refine Set.mem_range.mpr ⟨⟨i, ?_⟩, Encodable.decode₂_eq_some.mp hdec⟩
        simp only [Function.mem_support]
        rwa [hdec] at hn
    · intro i
      simp [g, Encodable.decode₂_encode]
  rw [heq]
  exact measurable_tsum_real hg

/-- Helper: `{c : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) | N ≤ c.1 ∧ c.1 ≤ C * N ∧ (K'' ∩ closure (spatialCube c.1 c.2)).Nonempty}`
is finite when `K''` is compact. -/
private theorem finite_admissible_cubes {k m : ℕ} {K'' : Set (Z k m)} (hK'' : IsCompact K'')
    (C N : ℕ) :
    {c : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) |
      N ≤ c.1 ∧ c.1 ≤ C * N ∧ (K'' ∩ closure (spatialCube c.1 c.2)).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hK''.isBounded.subset_closedBall (0 : Z k m)
  have hlevel : ∀ j : ℕ, {q : (Fin k → ℤ) × (Fin m → ℤ) |
      (K'' ∩ closure (spatialCube j q)).Nonempty}.Finite := by
    intro j
    have hsub : {q : (Fin k → ℤ) × (Fin m → ℤ) | (K'' ∩ closure (spatialCube j q)).Nonempty} ⊆
        Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (⌊-(2 : ℝ) ^ j * (R + 1)⌋ - 2) (⌈(2 : ℝ) ^ j * (R + 1)⌉ + 2)) ×ˢ
        Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (⌊-(2 : ℝ) ^ j * (R + 1)⌋ - 2) (⌈(2 : ℝ) ^ j * (R + 1)⌉ + 2)) := by
      rintro q ⟨x, hxK, hxcl⟩
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
      -- x ∈ closure (spatialCube j q) implies there is y ∈ spatialCube j q with dist y x < 1.
      obtain ⟨y, hy_cube, hy_ball⟩ := Metric.mem_closure_iff.mp hxcl 1 zero_lt_one
      have hy_norm : ‖y‖ ≤ R + 1 := by
        have hdist : ‖y - x‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hy_ball
        calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 + R := by linarith
          _ = R + 1 := add_comm _ _
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hcoord : ∀ (t : ℝ) (z : ℤ), |t| ≤ R + 1 → ⌊(2 : ℝ) ^ j * t⌋ = z →
          ⌊-(2 : ℝ) ^ j * (R + 1)⌋ - 2 ≤ z ∧ z ≤ ⌈(2 : ℝ) ^ j * (R + 1)⌉ + 2 := by
        intro t z ht hz
        have ht1 : -(R + 1) ≤ t := (abs_le.mp ht).1
        have ht2 : t ≤ R + 1 := (abs_le.mp ht).2
        have hfl1 : (z : ℝ) ≤ (2 : ℝ) ^ j * t := hz ▸ Int.floor_le _
        have hfl2 : (2 : ℝ) ^ j * t < (z : ℝ) + 1 := hz ▸ Int.lt_floor_add_one _
        have hlo : (⌊-(2 : ℝ) ^ j * (R + 1)⌋ : ℝ) ≤ -(2 : ℝ) ^ j * (R + 1) := Int.floor_le _
        have hhi : (2 : ℝ) ^ j * (R + 1) ≤ (⌈(2 : ℝ) ^ j * (R + 1)⌉ : ℝ) := Int.le_ceil _
        have hmul1 : -(2 : ℝ) ^ j * (R + 1) ≤ (2 : ℝ) ^ j * t := by nlinarith
        have hmul2 : (2 : ℝ) ^ j * t ≤ (2 : ℝ) ^ j * (R + 1) := by nlinarith
        constructor
        · have : ((⌊-(2 : ℝ) ^ j * (R + 1)⌋ - 2 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        · have : (z : ℝ) ≤ ((⌈(2 : ℝ) ^ j * (R + 1)⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
      · have hy1 : |y.1 i| ≤ R + 1 :=
          (PiLp.norm_apply_le y.1 i).trans ((norm_fst_le y).trans hy_norm)
        exact hcoord (y.1 i) (q.1 i) hy1 (congrFun (congrArg Prod.fst hy_cube) i)
      · have hy2 : |y.2 i| ≤ R + 1 :=
          (PiLp.norm_apply_le y.2 i).trans ((norm_snd_le y).trans hy_norm)
        exact hcoord (y.2 i) (q.2 i) hy2 (congrFun (congrArg Prod.snd hy_cube) i)
    exact ((Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod
      (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _)).subset hsub
  have hsub : {c : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) |
        N ≤ c.1 ∧ c.1 ≤ C * N ∧ (K'' ∩ closure (spatialCube c.1 c.2)).Nonempty} ⊆
      ⋃ j ∈ Set.Icc N (C * N), (fun q ↦ (j, q)) '' {q | (K'' ∩ closure (spatialCube j q)).Nonempty} := by
    rintro ⟨j, q⟩ ⟨h1, h2, h3⟩
    exact Set.mem_biUnion ⟨h1, h2⟩ ⟨q, h3, rfl⟩
  exact ((Set.finite_Icc N (C * N)).biUnion fun j _ ↦ (hlevel j).image _).subset hsub

/-- `borelSourceTest` is Borel measurable for compact `K''` and finite compactly supported `μ_src`. -/
theorem measurableSet_borelSourceTest {k m : ℕ} (part : RadialDyadicPartition m)
    {K'' : Set (Z k m)} (hK'' : IsCompact K'')
    (μ_src : Measure (Z k m)) [IsFiniteMeasure μ_src] (hsupp : μ_src K''ᶜ = 0)
    (σ : ℝ) (C : ℕ) (seq : AvgSeq) (a δ : ℝ) :
    MeasurableSet (borelSourceTest part K'' μ_src σ C seq a δ) := by
  -- Show dyadicBand part j μ (fun _ ↦ 1) (p.1, PA p.1 p.2) is measurable for μ_src and its cube restrictions.
  obtain ⟨R_s, hR_s⟩ := hK''.isBounded.subset_closedBall (0 : Z k m)
  let R₀ : ℝ := max R_s 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK''_sub : K'' ⊆ Metric.closedBall (0 : Z k m) R₀ :=
    hR_s.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hsupp_R : μ_src (Metric.closedBall 0 R₀)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK''_sub) hsupp
  have hmap_meas : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  have hmat_meas_equiv : Measurable (fun A : Mat k m ↦
      ((EuclideanSpace.equiv (Fin (m * k)) ℝ).symm fun idx : Fin (m * k) ↦
        A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 : E (m * k))) :=
    ((EuclideanSpace.equiv (Fin (m * k)) ℝ).symm.continuous.comp
      (continuous_pi fun idx ↦ (continuous_apply (finProdFinEquiv.symm idx).2).comp
        (continuous_apply (finProdFinEquiv.symm idx).1))).measurable
  have hcont_to_meas : ∀ (g : Mat k m × E m → ℝ), Continuous g →
      Measurable (fun p : Mat k m × Z k m ↦ g (p.1, PA p.1 p.2)) := by
    intro g hg
    let e_inv : E (m * k) → Mat k m := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
    have he_inv_cont : Continuous e_inv :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, j))).continuous
    have hgE : Continuous (fun q : E (m * k) × E m ↦ g (e_inv q.1, q.2)) :=
      hg.comp ((he_inv_cont.comp continuous_fst).prodMk continuous_snd)
    have hcomp : Measurable (fun p : Mat k m × Z k m ↦
        (fun q : E (m * k) × E m ↦ g (e_inv q.1, q.2))
          ((EuclideanSpace.equiv (Fin (m * k)) ℝ).symm fun idx : Fin (m * k) ↦
            p.1 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
           PA p.1 p.2)) :=
      hgE.measurable.comp ((hmat_meas_equiv.comp measurable_fst).prodMk continuous_PA.measurable)
    convert hcomp using 1
    funext p
    congr 1
    refine Prod.ext ?_ rfl
    ext i j
    have heq : (finProdFinEquiv.symm (finProdFinEquiv (i, j))) = (i, j) :=
      Equiv.symm_apply_apply finProdFinEquiv (i, j)
    change p.1 i j = p.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
    rw [heq]
  have hband_meas : ∀ (j : ℕ), Measurable (fun p : Mat k m × Z k m ↦
      dyadicBand part j μ_src (fun _ ↦ 1) (p.1, PA p.1 p.2)) := fun j ↦
    hcont_to_meas _ (contDiff_dyadicBand part j hR₀ μ_src hsupp_R measurable_const ⟨1, fun _ ↦ by norm_num⟩).continuous
  have hcube_band_meas : ∀ (jQ : ℕ) (qc : (Fin k → ℤ) × (Fin m → ℤ)) (j : ℕ),
      Measurable (fun p : Mat k m × Z k m ↦
        dyadicBand part j (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2)) := by
    intro jQ qc j
    have hsupp_q : (μ_src.restrict (spatialCube jQ qc)) (Metric.closedBall 0 R₀)ᶜ = 0 := by
      rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
      exact measure_mono_null Set.inter_subset_left hsupp_R
    exact hcont_to_meas _ (contDiff_dyadicBand part j hR₀ (μ_src.restrict (spatialCube jQ qc)) hsupp_q
      measurable_const ⟨1, fun _ ↦ by norm_num⟩).continuous
  have hraw_meas : Measurable (fun p : Mat k m × Z k m ↦ rawTrace part μ_src (p.1, PA p.1 p.2)) :=
    measurable_tsum_real hband_meas
  have hrawCube_meas : ∀ (jQ : ℕ) (qc : (Fin k → ℤ) × (Fin m → ℤ)),
      Measurable (fun p : Mat k m × Z k m ↦ rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2)) :=
    fun jQ qc ↦ measurable_tsum_real (hcube_band_meas jQ qc)
  -- Measurability of SourceTestAntecedent.
  have hant_meas : MeasurableSet {p : Mat k m × Z k m | SourceTestAntecedent part K'' μ_src p} := by
    have h1 : MeasurableSet {p : Mat k m × Z k m |
        Summable (fun j : ℕ ↦ dyadicBand part j μ_src (fun _ ↦ 1) (p.1, PA p.1 p.2))} :=
      measurableSet_summable_real hband_meas
    have h2 : MeasurableSet {p : Mat k m × Z k m | 0 ≤ rawTrace part μ_src (p.1, PA p.1 p.2)} :=
      measurableSet_le measurable_const hraw_meas
    have h3 : MeasurableSet {p : Mat k m × Z k m | ∀ jQ qc,
        Summable (fun j : ℕ ↦ dyadicBand part j (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2)) ∧
        0 ≤ rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2)} := by
      have heq : {p : Mat k m × Z k m | ∀ jQ qc,
          Summable (fun j : ℕ ↦ dyadicBand part j (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2)) ∧
          0 ≤ rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2)} =
          ⋂ jQ : ℕ, ⋂ qc : (Fin k → ℤ) × (Fin m → ℤ),
            ({p | Summable (fun j : ℕ ↦ dyadicBand part j (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2))} ∩
             {p | 0 ≤ rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2)}) := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun jQ ↦ MeasurableSet.iInter fun qc ↦
        (measurableSet_summable_real (hcube_band_meas jQ qc)).inter
          (measurableSet_le measurable_const (hrawCube_meas jQ qc))
    have h4 : MeasurableSet {p : Mat k m × Z k m | ∀ jQ qc,
        PA p.1 p.2 ∉ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc)) →
        rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) = 0} := by
      have heq : {p : Mat k m × Z k m | ∀ jQ qc,
          PA p.1 p.2 ∉ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc)) →
          rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) = 0} =
          ⋂ jQ : ℕ, ⋂ qc : (Fin k → ℤ) × (Fin m → ℤ),
            ({p | PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc))} ∪
             {p | rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) = 0}) := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
        exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by tauto
      rw [heq]
      refine MeasurableSet.iInter fun jQ ↦ MeasurableSet.iInter fun qc ↦ MeasurableSet.union ?_ ?_
      · -- {p | PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc))} is closed by compactness!
        have hcomp : IsCompact (K'' ∩ closure (spatialCube jQ qc)) :=
          hK''.inter_right isClosed_closure
        have hcl : IsClosed {p : Mat k m × Z k m |
            PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc))} := by
          have heq' : {p : Mat k m × Z k m |
              PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc))} =
              {p : Mat k m × Z k m | {x' ∈ K'' ∩ closure (spatialCube jQ qc) | PA p.1 x' = PA p.1 p.2} ⊆ ∅}ᶜ := by
            ext p
            simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_compl_iff, Set.subset_empty_iff,
              Set.eq_empty_iff_forall_notMem, not_forall, not_not]
          rw [heq']
          exact (isOpen_fiber_subset_of_isCompact hcomp isOpen_empty).isClosed_compl
        exact hcl.measurableSet
      · exact measurableSet_eq_fun (hrawCube_meas jQ qc) measurable_const
    have h5 : MeasurableSet {p : Mat k m × Z k m | ∀ jQ,
        ∑' qc, rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) = rawTrace part μ_src (p.1, PA p.1 p.2)} := by
      have heq : {p : Mat k m × Z k m | ∀ jQ,
          ∑' qc, rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) = rawTrace part μ_src (p.1, PA p.1 p.2)} =
          ⋂ jQ : ℕ, {p | ∑' qc, rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
            rawTrace part μ_src (p.1, PA p.1 p.2)} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun jQ ↦
        measurableSet_eq_fun (measurable_tsum_real_countable (hrawCube_meas jQ)) hraw_meas
    have h6 : MeasurableSet {p : Mat k m × Z k m | ∀ jQ qc (ch : Finset ((Fin k → ℤ) × (Fin m → ℤ))),
        spatialCube jQ qc = (⋃ q' ∈ ch, spatialCube (jQ + 1) q') →
        rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
          ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' (p.1, PA p.1 p.2)} := by
      have heq : {p : Mat k m × Z k m | ∀ jQ qc (ch : Finset ((Fin k → ℤ) × (Fin m → ℤ))),
          spatialCube jQ qc = (⋃ q' ∈ ch, spatialCube (jQ + 1) q') →
          rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
            ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' (p.1, PA p.1 p.2)} =
          ⋂ jQ : ℕ, ⋂ qc : (Fin k → ℤ) × (Fin m → ℤ),
            ⋂ ch : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
              ⋂ (_ : spatialCube jQ qc = (⋃ q' ∈ ch, spatialCube (jQ + 1) q')),
                {p | rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
                  ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' (p.1, PA p.1 p.2)} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun jQ ↦ MeasurableSet.iInter fun qc ↦
        MeasurableSet.iInter fun ch ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_eq_fun (hrawCube_meas jQ qc)
            (Finset.measurable_sum ch fun q' _ ↦ hrawCube_meas (jQ + 1) q')
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  -- Measurability of residualTrace for each N (finite sSup of admissible collections!).
  have hres_meas : ∀ N : ℕ, Measurable (fun p : Mat k m × Z k m ↦
      residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2)) := by
    intro N
    let pool : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) :=
      (finite_admissible_cubes hK'' C N).toFinset
    classical
    let adm : Finset (Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ)))) :=
      pool.powerset.filter fun coll ↦ IsAdmissibleCubeColl K'' σ C N coll
    have hadm_iff : ∀ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
        coll ∈ adm ↔ IsAdmissibleCubeColl K'' σ C N coll := fun coll ↦ by
      simp only [adm, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun c hc ↦ ?_, h⟩⟩
      exact (finite_admissible_cubes hK'' C N).mem_toFinset.mpr (h.1 c hc)
    have hsup_meas : Measurable (fun p : Mat k m × Z k m ↦
        sSup {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
          IsAdmissibleCubeColl K'' σ C N coll ∧
          v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)}) := by
      by_cases hne : adm.Nonempty
      · have heq : (fun p : Mat k m × Z k m ↦
            sSup {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
              IsAdmissibleCubeColl K'' σ C N coll ∧
              v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)}) =
            fun p ↦ adm.sup' hne (fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) := by
          funext p
          have hset : {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
              IsAdmissibleCubeColl K'' σ C N coll ∧
              v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)} =
              (adm.image fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2) : Set ℝ) := by
            ext v
            simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hadm_iff]
            exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.symm⟩, fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.symm⟩⟩
          rw [hset, Finset.coe_image]
          exact (Finset.sup'_eq_csSup_image (s := adm) hne _).symm
        rw [heq]
        have hsup_gen : ∀ (S : Finset (Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))))) (hS : S.Nonempty),
            Measurable (fun p : Mat k m × Z k m ↦
              S.sup' hS (fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2))) := by
          intro S
          refine Finset.induction_on S (fun h ↦ absurd h (by simp)) ?_
          intro a s ha ih _
          by_cases hs : s.Nonempty
          · have heq' : (fun p : Mat k m × Z k m ↦
                (insert a s).sup' (Finset.insert_nonempty a s)
                  (fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2))) =
                fun p ↦ max (∑ c ∈ a, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2))
                  (s.sup' hs (fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2))) := by
              funext p; exact Finset.sup'_insert hs _
            rw [heq']
            exact (Finset.measurable_sum a fun c _ ↦ hrawCube_meas c.1 c.2).max (ih hs)
          · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
            have heq' : (fun p : Mat k m × Z k m ↦
                (insert a ∅ : Finset _).sup' (Finset.insert_nonempty a ∅)
                  (fun coll ↦ ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2))) =
                fun p ↦ ∑ c ∈ a, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2) := by
              funext p; exact Finset.sup'_singleton _
            rw [heq']
            exact Finset.measurable_sum a fun c _ ↦ hrawCube_meas c.1 c.2
        exact hsup_gen adm hne
      · have heq : (fun p : Mat k m × Z k m ↦
            sSup {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
              IsAdmissibleCubeColl K'' σ C N coll ∧
              v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)}) =
            fun _ ↦ (0 : ℝ) := by
          funext p
          have hemp : {v : ℝ | ∃ coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
              IsAdmissibleCubeColl K'' σ C N coll ∧
              v = ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)} = ∅ := by
            ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro coll hcoll _
            exact hne ⟨coll, (hadm_iff coll).mpr hcoll⟩
          rw [hemp, Real.sSup_empty]
        rw [heq]; exact measurable_const
    exact hraw_meas.sub hsup_meas
  -- For each d, seq.lam d {N | 1 ≤ N ∧ residualTrace < δ * rawTrace} is a finite sum of measurable indicators!
  have hlam_meas : ∀ d : ℕ, Measurable (fun p : Mat k m × Z k m ↦
      seq.lam d {N : ℕ | 1 ≤ N ∧
        residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
          δ * rawTrace part μ_src (p.1, PA p.1 p.2)}) := by
    intro d
    obtain ⟨S, hS⟩ := seq.fin_supp d
    have heq : (fun p : Mat k m × Z k m ↦
        seq.lam d {N : ℕ | 1 ≤ N ∧
          residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
            δ * rawTrace part μ_src (p.1, PA p.1 p.2)}) =
        fun p ↦ ∑ N ∈ S,
          ({q : Mat k m × Z k m | 1 ≤ N ∧
            residualTrace part K'' μ_src σ C N (q.1, PA q.1 q.2) <
              δ * rawTrace part μ_src (q.1, PA q.1 q.2)}).indicator (fun _ ↦ seq.lam d {N}) p := by
      funext p
      set A : Set ℕ := {N : ℕ | 1 ≤ N ∧
        residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
          δ * rawTrace part μ_src (p.1, PA p.1 p.2)}
      have hA_eq : seq.lam d A = seq.lam d (A ∩ (S : Set ℕ)) := by
        have h1 : A ⊆ (A ∩ (S : Set ℕ)) ∪ (S : Set ℕ)ᶜ := fun N hN ↦ by
          by_cases hNS : N ∈ S
          · exact Or.inl ⟨hN, hNS⟩
          · exact Or.inr hNS
        refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
        calc seq.lam d A ≤ seq.lam d ((A ∩ (S : Set ℕ)) ∪ (S : Set ℕ)ᶜ) := measure_mono h1
          _ ≤ seq.lam d (A ∩ (S : Set ℕ)) + seq.lam d (S : Set ℕ)ᶜ := measure_union_le _ _
          _ = seq.lam d (A ∩ (S : Set ℕ)) := by rw [hS, add_zero]
      rw [hA_eq]
      classical
      have hfin_eq : A ∩ (S : Set ℕ) = ⋃ N ∈ S.filter (· ∈ A), ({N} : Set ℕ) := by
        ext N; simp [and_comm]
      rw [hfin_eq, measure_biUnion_finset]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        by_cases hNA : N ∈ A
        · have hmem : p ∈ {q : Mat k m × Z k m | 1 ≤ N ∧
              residualTrace part K'' μ_src σ C N (q.1, PA q.1 q.2) <
                δ * rawTrace part μ_src (q.1, PA q.1 q.2)} := hNA
          simp [hNA, Set.indicator_of_mem hmem]
        · have hnot : p ∉ {q : Mat k m × Z k m | 1 ≤ N ∧
              residualTrace part K'' μ_src σ C N (q.1, PA q.1 q.2) <
                δ * rawTrace part μ_src (q.1, PA q.1 q.2)} := hNA
          simp [hNA, Set.indicator_of_notMem hnot]
      · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
      · intro a _; exact measurableSet_singleton a
    rw [heq]
    refine Finset.measurable_sum S fun N _ ↦ ?_
    have hset_N : MeasurableSet {q : Mat k m × Z k m | 1 ≤ N ∧
        residualTrace part K'' μ_src σ C N (q.1, PA q.1 q.2) <
          δ * rawTrace part μ_src (q.1, PA q.1 q.2)} := by
      by_cases hN : 1 ≤ N
      · simp only [hN, true_and]
        exact measurableSet_lt (hres_meas N) (measurable_const.mul hraw_meas)
      · simp [hN]
    exact measurable_const.indicator hset_N
  have hliminf_meas : Measurable (fun p : Mat k m × Z k m ↦
      Filter.liminf (fun d ↦ seq.lam d {N : ℕ | 1 ≤ N ∧
        residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
          δ * rawTrace part μ_src (p.1, PA p.1 p.2)}) Filter.atTop) :=
    Measurable.liminf hlam_meas
  have hpos_meas : MeasurableSet {p : Mat k m × Z k m | 0 < rawTrace part μ_src (p.1, PA p.1 p.2)} :=
    measurableSet_lt measurable_const hraw_meas
  have hconcl_meas : MeasurableSet {p : Mat k m × Z k m |
      ENNReal.ofReal (δ ^ a) ≤
        Filter.liminf (fun d ↦ seq.lam d {N : ℕ | 1 ≤ N ∧
          residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
            δ * rawTrace part μ_src (p.1, PA p.1 p.2)}) Filter.atTop} :=
    measurableSet_le measurable_const hliminf_meas
  have heq_main : borelSourceTest part K'' μ_src σ C seq a δ =
      {p | SourceTestAntecedent part K'' μ_src p}ᶜ ∪
      ({p | 0 < rawTrace part μ_src (p.1, PA p.1 p.2)}ᶜ ∪
       {p | ENNReal.ofReal (δ ^ a) ≤
          Filter.liminf (fun d ↦ seq.lam d {N : ℕ | 1 ≤ N ∧
            residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) <
              δ * rawTrace part μ_src (p.1, PA p.1 p.2)}) Filter.atTop}) := by
    ext p
    simp only [borelSourceTest, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [heq_main]
  exact hant_meas.compl.union (hpos_meas.compl.union hconcl_meas)

/-- Helper: dyadic ancestor of cell `q` at level `n` to level `j ≤ n`. -/
private def spatialAncestor {k m : ℕ} (j n : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    (Fin k → ℤ) × (Fin m → ℤ) :=
  (fun i ↦ q.1 i / (2 : ℤ) ^ (n - j), fun i ↦ q.2 i / (2 : ℤ) ^ (n - j))

private theorem spatialCube_subset_ancestor {k m : ℕ} {j n : ℕ} (hjn : j ≤ n)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    spatialCube n q ⊆ spatialCube j (spatialAncestor j n q) := by
  intro x hx
  have h1 : ∀ (t : ℝ) (z : ℤ), ⌊(2 : ℝ) ^ n * t⌋ = z →
      ⌊(2 : ℝ) ^ j * t⌋ = z / (2 : ℤ) ^ (n - j) := by
    intro t z hz
    have hpow : (2 : ℝ) ^ n * t = ((2 : ℤ) ^ (n - j) : ℝ) * ((2 : ℝ) ^ j * t) := by
      have : n = (n - j) + j := (Nat.sub_add_cancel hjn).symm
      conv_lhs => rw [this, pow_add]
      push_cast; ring
    have hfl1 : (z : ℝ) ≤ (2 : ℝ) ^ n * t := hz ▸ Int.floor_le _
    have hfl2 : (2 : ℝ) ^ n * t < (z : ℝ) + 1 := hz ▸ Int.lt_floor_add_one _
    set D : ℤ := (2 : ℤ) ^ (n - j)
    have hD_pos : (0 : ℤ) < D := by positivity
    have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hpow' : (2 : ℝ) ^ n * t = (D : ℝ) * ((2 : ℝ) ^ j * t) := by
      simpa [D] using hpow
    have hdiv_le : ((z / D : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * t := by
      have hmul : (z / D) * D ≤ z := Int.ediv_mul_le z hD_pos.ne'
      have hmulR : ((z / D : ℤ) : ℝ) * (D : ℝ) ≤ (z : ℝ) := by exact_mod_cast hmul
      rw [hpow'] at hfl1
      nlinarith
    have hlt_succ : (2 : ℝ) ^ j * t < ((z / D : ℤ) : ℝ) + 1 := by
      have hmod : z < (z / D + 1) * D := by
        have h1' : D * (z / D) + z % D = z := Int.mul_ediv_add_emod z D
        have h2' : z % D < D := Int.emod_lt_of_pos z hD_pos
        linarith
      have hle' : z + 1 ≤ (z / D + 1) * D := hmod
      have hleR : (z : ℝ) + 1 ≤ (((z / D : ℤ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hle'
      rw [hpow'] at hfl2
      nlinarith
    exact Int.floor_eq_iff.mpr ⟨hdiv_le, hlt_succ⟩
  exact Prod.ext
    (funext fun i ↦ h1 (x.1 i) (q.1 i) (congrFun (congrArg Prod.fst hx) i))
    (funext fun i ↦ h1 (x.2 i) (q.2 i) (congrFun (congrArg Prod.snd hx) i))

private theorem spatialCube_ancestor_eq_iff {k m : ℕ} {j n : ℕ} (hjn : j ≤ n)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) (q₀ : (Fin k → ℤ) × (Fin m → ℤ)) :
    spatialCube n q ⊆ spatialCube j q₀ ↔ spatialAncestor j n q = q₀ := by
  constructor
  · intro hsub
    -- Pick the center of spatialCube n q, which lies in spatialCube n q.
    let x₀ : Z k m :=
      (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ)),
       WithLp.toLp 2 fun i ↦ ((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ)))
    have hx₀_mem : x₀ ∈ spatialCube n q := by
      have h2n : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · change ⌊(2 : ℝ) ^ n * (((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ)))⌋ = q.1 i
        rw [show (2 : ℝ) ^ n * (((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ))) =
            (q.1 i : ℝ) + 1 / 2 by linear_combination ((q.1 i : ℝ) + 1 / 2) * h2n]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      · change ⌊(2 : ℝ) ^ n * (((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ)))⌋ = q.2 i
        rw [show (2 : ℝ) ^ n * (((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ))) =
            (q.2 i : ℝ) + 1 / 2 by linear_combination ((q.2 i : ℝ) + 1 / 2) * h2n]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have h1 : spatialCell j x₀ = q₀ := hsub hx₀_mem
    have h2 : spatialCell j x₀ = spatialAncestor j n q := spatialCube_subset_ancestor hjn q hx₀_mem
    exact h2.symm.trans h1
  · rintro rfl; exact spatialCube_subset_ancestor hjn q

private theorem spatialCube_disjoint_or_nested {k m : ℕ}
    {j₁ j₂ : ℕ} {q₁ q₂ : (Fin k → ℤ) × (Fin m → ℤ)} (hle : j₁ ≤ j₂) :
    Disjoint (spatialCube j₁ q₁) (spatialCube j₂ q₂) ∨ spatialCube j₂ q₂ ⊆ spatialCube j₁ q₁ := by
  by_cases h : spatialAncestor j₁ j₂ q₂ = q₁
  · exact Or.inr (h ▸ spatialCube_subset_ancestor hle q₂)
  · left
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h2 := spatialCube_subset_ancestor hle q₂ hx2
    exact h (h2.symm.trans hx1)

/-- Tree-additivity down `d` levels from `SourceTestAntecedent`: for any finite set `F` of
level-`n` cells containing all active level-`n` descendants of `(jQ, qc)` (with `jQ ≤ n`),
`∑ q ∈ F with ancestor q = qc, rawCubeTrace n q ≤ rawCubeTrace jQ qc`. -/
private theorem sum_descendants_rawCubeTrace_le {k m : ℕ} (part : RadialDyadicPartition m)
    {K'' : Set (Z k m)} (μ_src : Measure (Z k m)) {p : Mat k m × Z k m}
    (hant : SourceTestAntecedent part K'' μ_src p) :
    ∀ (d : ℕ) (jQ : ℕ) (qc : (Fin k → ℤ) × (Fin m → ℤ))
      (F : Finset ((Fin k → ℤ) × (Fin m → ℤ))),
      (∀ q ∈ F, spatialCube (jQ + d) q ⊆ spatialCube jQ qc) →
      ∑ q ∈ F, rawCubeTrace part μ_src (jQ + d) q (p.1, PA p.1 p.2) ≤
        rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) := by
  intro d
  induction d with
  | zero =>
    intro jQ qc F hF
    by_cases hmem : qc ∈ F
    · have hF_eq : F = {qc} := by
        ext q
        simp only [Finset.mem_singleton]
        constructor
        · intro hq
          have h1 := (spatialCube_ancestor_eq_iff le_rfl q qc).mp (hF q hq)
          simpa [spatialAncestor] using h1
        · rintro rfl; exact hmem
      rw [hF_eq, Finset.sum_singleton]
      exact le_rfl
    · have hF_eq : F = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have h1 := (spatialCube_ancestor_eq_iff le_rfl q qc).mp (hF q hq)
        have h2 : q = qc := by simpa [spatialAncestor] using h1
        exact hmem (h2 ▸ hq)
      rw [hF_eq, Finset.sum_empty]
      exact (hant.2.2.1 jQ qc).2
  | succ d ih =>
    intro jQ qc F hF
    -- Express spatialCube jQ qc as the union of its 2^{k+m} children at level jQ + 1.
    let ch : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
      (Finset.univ : Finset ((Fin k → Bool) × (Fin m → Bool))).image fun b ↦
        (fun i ↦ 2 * qc.1 i + if b.1 i then 1 else 0,
         fun i ↦ 2 * qc.2 i + if b.2 i then 1 else 0)
    have hch_eq : spatialCube jQ qc = ⋃ q' ∈ ch, spatialCube (jQ + 1) q' := by
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        let b : (Fin k → Bool) × (Fin m → Bool) :=
          (fun i ↦ decide (⌊(2 : ℝ) ^ (jQ + 1) * x.1 i⌋ = 2 * qc.1 i + 1),
           fun i ↦ decide (⌊(2 : ℝ) ^ (jQ + 1) * x.2 i⌋ = 2 * qc.2 i + 1))
        refine ⟨(fun i ↦ 2 * qc.1 i + if b.1 i then 1 else 0,
                 fun i ↦ 2 * qc.2 i + if b.2 i then 1 else 0),
          Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, ?_⟩
        have hcoord : ∀ (t : ℝ) (z : ℤ), ⌊(2 : ℝ) ^ jQ * t⌋ = z →
            ⌊(2 : ℝ) ^ (jQ + 1) * t⌋ = 2 * z + if decide (⌊(2 : ℝ) ^ (jQ + 1) * t⌋ = 2 * z + 1) then 1 else 0 := by
          intro t z hz
          have h1 : (z : ℝ) ≤ (2 : ℝ) ^ jQ * t := hz ▸ Int.floor_le _
          have h2 : (2 : ℝ) ^ jQ * t < (z : ℝ) + 1 := hz ▸ Int.lt_floor_add_one _
          have hpow : (2 : ℝ) ^ (jQ + 1) * t = 2 * ((2 : ℝ) ^ jQ * t) := by rw [pow_succ']; ring
          have hlo : 2 * z ≤ ⌊(2 : ℝ) ^ (jQ + 1) * t⌋ := by
            refine Int.le_floor.mpr ?_; rw [hpow]; push_cast; linarith
          have hhi : ⌊(2 : ℝ) ^ (jQ + 1) * t⌋ < 2 * z + 2 := by
            have : (⌊(2 : ℝ) ^ (jQ + 1) * t⌋ : ℝ) < ((2 * z + 2 : ℤ) : ℝ) := by
              have hfl : (⌊(2 : ℝ) ^ (jQ + 1) * t⌋ : ℝ) ≤ (2 : ℝ) ^ (jQ + 1) * t := Int.floor_le _
              push_cast; linarith
            exact_mod_cast this
          by_cases hcase : ⌊(2 : ℝ) ^ (jQ + 1) * t⌋ = 2 * z + 1
          · simp [hcase]
          · simp only [hcase, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
        exact Prod.ext
          (funext fun i ↦ hcoord (x.1 i) (qc.1 i) (congrFun (congrArg Prod.fst hx) i))
          (funext fun i ↦ hcoord (x.2 i) (qc.2 i) (congrFun (congrArg Prod.snd hx) i))
      · rintro ⟨q', hq'ch, hxq'⟩
        rcases Finset.mem_image.mp hq'ch with ⟨b, _, rfl⟩
        have hsub := spatialCube_subset_ancestor (Nat.le_succ jQ)
          (fun i ↦ 2 * qc.1 i + if b.1 i then 1 else 0,
           fun i ↦ 2 * qc.2 i + if b.2 i then 1 else 0) hxq'
        have hanc : spatialAncestor jQ (jQ + 1)
            (fun i ↦ 2 * qc.1 i + if b.1 i then 1 else 0,
             fun i ↦ 2 * qc.2 i + if b.2 i then 1 else 0) = qc := by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · simp only [spatialAncestor, Nat.add_sub_cancel_left, pow_one]
            cases b.1 i <;> simp <;> omega
          · simp only [spatialAncestor, Nat.add_sub_cancel_left, pow_one]
            cases b.2 i <;> simp <;> omega
        rwa [hanc] at hsub
    have hsplit_tr : rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
        ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' (p.1, PA p.1 p.2) :=
      hant.2.2.2.2.2 jQ qc ch hch_eq
    rw [hsplit_tr]
    -- Partition F by ancestor at level jQ + 1.
    have hF_map : ∀ q ∈ F, spatialAncestor (jQ + 1) (jQ + (d + 1)) q ∈ ch := by
      intro q hq
      -- The center of spatialCube (jQ + (d+1)) q lies in spatialCube jQ qc = ⋃ q' ∈ ch, spatialCube (jQ+1) q'.
      let n' := jQ + (d + 1)
      let x₀ : Z k m :=
        (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ)),
         WithLp.toLp 2 fun i ↦ ((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ)))
      have hx₀_mem : x₀ ∈ spatialCube n' q := by
        have h2n : (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(n' : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · change ⌊(2 : ℝ) ^ n' * (((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ)))⌋ = q.1 i
          rw [show (2 : ℝ) ^ n' * (((q.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ))) =
              (q.1 i : ℝ) + 1 / 2 by linear_combination ((q.1 i : ℝ) + 1 / 2) * h2n]
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        · change ⌊(2 : ℝ) ^ n' * (((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ)))⌋ = q.2 i
          rw [show (2 : ℝ) ^ n' * (((q.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n' : ℤ))) =
              (q.2 i : ℝ) + 1 / 2 by linear_combination ((q.2 i : ℝ) + 1 / 2) * h2n]
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hx₀_qc : x₀ ∈ spatialCube jQ qc := hF q hq hx₀_mem
      rw [hch_eq] at hx₀_qc
      obtain ⟨q', hq'ch, hx₀_q'⟩ := Set.mem_iUnion₂.mp hx₀_qc
      have hanc := spatialCube_subset_ancestor (by omega : jQ + 1 ≤ n') q hx₀_mem
      have heq : spatialAncestor (jQ + 1) n' q = q' := hanc.symm.trans hx₀_q'
      rwa [heq]
    classical
    calc ∑ q ∈ F, rawCubeTrace part μ_src (jQ + (d + 1)) q (p.1, PA p.1 p.2)
        = ∑ q' ∈ ch, ∑ q ∈ F.filter (fun q ↦ spatialAncestor (jQ + 1) (jQ + (d + 1)) q = q'),
            rawCubeTrace part μ_src (jQ + (d + 1)) q (p.1, PA p.1 p.2) := by
          rw [Finset.sum_fiberwise_of_maps_to hF_map]
      _ ≤ ∑ q' ∈ ch, rawCubeTrace part μ_src (jQ + 1) q' (p.1, PA p.1 p.2) := by
          refine Finset.sum_le_sum fun q' _ ↦ ?_
          have hshift : jQ + (d + 1) = (jQ + 1) + d := by omega
          rw [hshift]
          refine ih (jQ + 1) q' _ fun q hq ↦ ?_
          have hq' : spatialAncestor (jQ + 1) ((jQ + 1) + d) q = q' := (Finset.mem_filter.mp hq).2
          have hsub := spatialCube_subset_ancestor (by omega : jQ + 1 ≤ (jQ + 1) + d) q
          rwa [hq'] at hsub

/-- Helper: at level `j`, the number of spatial cubes whose closure meets a set of diameter `< 2⁻ʲ`
is at most `4^{k + m}`. -/
private theorem card_cubes_meeting_small_set_le {k m : ℕ} (j : ℕ)
    (S : Set (Z k m)) (hS_diam : ∀ w ∈ S, ∀ w' ∈ S, dist w w' < (2 : ℝ) ^ (-(j : ℤ)))
    (pool : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))))
    (hpool : ∀ cube ∈ pool, cube.1 = j ∧ (closure (spatialCube cube.1 cube.2) ∩ S).Nonempty) :
    (pool.card : ℝ) ≤ (4 : ℝ) ^ (k + m) := by
  classical
  by_cases hne : pool.Nonempty
  · obtain ⟨cube₀, hcube₀⟩ := hne
    obtain ⟨w₀, _, hw₀S⟩ := (hpool cube₀ hcube₀).2
    have hbox : ∀ cube ∈ pool,
        (∀ (a : Fin k), ⌊(2 : ℝ) ^ j * w₀.1 a⌋ - 2 ≤ cube.2.1 a ∧
          cube.2.1 a ≤ ⌊(2 : ℝ) ^ j * w₀.1 a⌋ + 1) ∧
        (∀ (b : Fin m), ⌊(2 : ℝ) ^ j * w₀.2 b⌋ - 2 ≤ cube.2.2 b ∧
          cube.2.2 b ≤ ⌊(2 : ℝ) ^ j * w₀.2 b⌋ + 1) := by
      intro cube hcube
      have hj_eq : cube.1 = j := (hpool cube hcube).1
      obtain ⟨w, hwcl, hwS⟩ := (hpool cube hcube).2
      have hdist_w : dist w w₀ < (2 : ℝ) ^ (-(j : ℤ)) := hS_diam w hwS w₀ hw₀S
      have hcoord : ∀ (t t₀ : ℝ) (z : ℤ), |t - t₀| < (2 : ℝ) ^ (-(j : ℤ)) →
          (z : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ t ∧ t ≤ ((z : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) →
          ⌊(2 : ℝ) ^ j * t₀⌋ - 2 ≤ z ∧ z ≤ ⌊(2 : ℝ) ^ j * t₀⌋ + 1 := by
        intro t t₀ z htdiff ⟨hzlo, hzhi⟩
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h2jr : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
        have htd : |(2 : ℝ) ^ j * t - (2 : ℝ) ^ j * t₀| < 1 := by
          rw [← mul_sub, abs_mul, abs_of_pos h2j]
          calc (2 : ℝ) ^ j * |t - t₀| < (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) :=
                mul_lt_mul_of_pos_left htdiff h2j
            _ = 1 := h2jr
        have hz1 : (z : ℝ) ≤ (2 : ℝ) ^ j * t := by
          have := mul_le_mul_of_nonneg_left hzlo h2j.le
          linarith [show (2 : ℝ) ^ j * ((z : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) = (z : ℝ) by
            linear_combination (z : ℝ) * h2jr]
        have hz2 : (2 : ℝ) ^ j * t ≤ (z : ℝ) + 1 := by
          have := mul_le_mul_of_nonneg_left hzhi h2j.le
          linarith [show (2 : ℝ) ^ j * (((z : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) = (z : ℝ) + 1 by
            linear_combination ((z : ℝ) + 1) * h2jr]
        have hfl1 : (⌊(2 : ℝ) ^ j * t₀⌋ : ℝ) ≤ (2 : ℝ) ^ j * t₀ := Int.floor_le _
        have hfl2 : (2 : ℝ) ^ j * t₀ < (⌊(2 : ℝ) ^ j * t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have htd1 := (abs_lt.mp htd).1
        have htd2 := (abs_lt.mp htd).2
        constructor
        · have : ((⌊(2 : ℝ) ^ j * t₀⌋ - 2 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
          have : ⌊(2 : ℝ) ^ j * t₀⌋ - 2 < z := by exact_mod_cast this
          omega
        · have : (z : ℝ) < ((⌊(2 : ℝ) ^ j * t₀⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          have : z < ⌊(2 : ℝ) ^ j * t₀⌋ + 2 := by exact_mod_cast this
          omega
      have hcl_coord : ∀ (a : Fin k),
          (cube.2.1 a : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ w.1 a ∧
          w.1 a ≤ ((cube.2.1 a : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) := by
        intro a
        rw [hj_eq] at hwcl
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h2jr : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
        have hsub : spatialCube j cube.2 ⊆
            {y : Z k m | (cube.2.1 a : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ y.1 a ∧
              y.1 a ≤ ((cube.2.1 a : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))} := by
          intro y hy
          have hya : ⌊(2 : ℝ) ^ j * y.1 a⌋ = cube.2.1 a := congrFun (congrArg Prod.fst hy) a
          have h1 := hya ▸ Int.floor_le ((2 : ℝ) ^ j * y.1 a)
          have h2 := hya ▸ Int.lt_floor_add_one ((2 : ℝ) ^ j * y.1 a)
          have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)))
          have h4 := mul_le_mul_of_nonneg_right h2.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)))
          have hy_eq : (2 : ℝ) ^ j * y.1 a * (2 : ℝ) ^ (-(j : ℤ)) = y.1 a := by
            linear_combination y.1 a * h2jr
          exact ⟨by linarith, by linarith⟩
        have hcl_set : IsClosed {y : Z k m | (cube.2.1 a : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ y.1 a ∧
            y.1 a ≤ ((cube.2.1 a : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))} :=
          (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst)).inter
            (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst) continuous_const)
        exact closure_minimal hsub hcl_set hwcl
      have hcl_coord2 : ∀ (b : Fin m),
          (cube.2.2 b : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ w.2 b ∧
          w.2 b ≤ ((cube.2.2 b : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) := by
        intro b
        rw [hj_eq] at hwcl
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h2jr : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
        have hsub : spatialCube j cube.2 ⊆
            {y : Z k m | (cube.2.2 b : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ y.2 b ∧
              y.2 b ≤ ((cube.2.2 b : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))} := by
          intro y hy
          have hyb : ⌊(2 : ℝ) ^ j * y.2 b⌋ = cube.2.2 b := congrFun (congrArg Prod.snd hy) b
          have h1 := hyb ▸ Int.floor_le ((2 : ℝ) ^ j * y.2 b)
          have h2 := hyb ▸ Int.lt_floor_add_one ((2 : ℝ) ^ j * y.2 b)
          have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)))
          have h4 := mul_le_mul_of_nonneg_right h2.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)))
          have hy_eq : (2 : ℝ) ^ j * y.2 b * (2 : ℝ) ^ (-(j : ℤ)) = y.2 b := by
            linear_combination y.2 b * h2jr
          exact ⟨by linarith, by linarith⟩
        have hcl_set : IsClosed {y : Z k m | (cube.2.2 b : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ y.2 b ∧
            y.2 b ≤ ((cube.2.2 b : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))} :=
          (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp continuous_snd)).inter
            (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp continuous_snd) continuous_const)
        exact closure_minimal hsub hcl_set hwcl
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · have ha_diff : |w.1 a - w₀.1 a| < (2 : ℝ) ^ (-(j : ℤ)) :=
          lt_of_le_of_lt ((PiLp.norm_apply_le (w.1 - w₀.1) a).trans
            ((norm_fst_le (w - w₀)).trans (by rw [← dist_eq_norm]))) hdist_w
        exact hcoord (w.1 a) (w₀.1 a) (cube.2.1 a) ha_diff (hcl_coord a)
      · have hb_diff : |w.2 b - w₀.2 b| < (2 : ℝ) ^ (-(j : ℤ)) :=
          lt_of_le_of_lt ((PiLp.norm_apply_le (w.2 - w₀.2) b).trans
            ((norm_snd_le (w - w₀)).trans (by rw [← dist_eq_norm]))) hdist_w
        exact hcoord (w.2 b) (w₀.2 b) (cube.2.2 b) hb_diff (hcl_coord2 b)
    let box : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) :=
      (Finset.univ : Finset ((Fin k → Fin 4) × (Fin m → Fin 4))).image fun g ↦
        (j, (fun a ↦ ⌊(2 : ℝ) ^ j * w₀.1 a⌋ - 2 + (g.1 a : ℤ),
             fun b ↦ ⌊(2 : ℝ) ^ j * w₀.2 b⌋ - 2 + (g.2 b : ℤ)))
    have hsub_box : pool ⊆ box := by
      intro cube hcube
      have hj_eq : cube.1 = j := (hpool cube hcube).1
      obtain ⟨h1, h2⟩ := hbox cube hcube
      let g1 : Fin k → Fin 4 := fun a ↦
        ⟨(cube.2.1 a - (⌊(2 : ℝ) ^ j * w₀.1 a⌋ - 2)).toNat, by have := h1 a; omega⟩
      let g2 : Fin m → Fin 4 := fun b ↦
        ⟨(cube.2.2 b - (⌊(2 : ℝ) ^ j * w₀.2 b⌋ - 2)).toNat, by have := h2 b; omega⟩
      refine Finset.mem_image.mpr ⟨(g1, g2), Finset.mem_univ _, ?_⟩
      refine Prod.ext hj_eq.symm (Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_))
      · have := h1 a; simp only [g1]; omega
      · have := h2 b; simp only [g2]; omega
    have hcard_le : pool.card ≤ 4 ^ (k + m) := by
      calc pool.card ≤ box.card := Finset.card_le_card hsub_box
        _ ≤ (Finset.univ : Finset ((Fin k → Fin 4) × (Fin m → Fin 4))).card := Finset.card_image_le
        _ = 4 ^ (k + m) := by simp [pow_add]
    exact_mod_cast hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Helper: weak cluster point extraction for a sequence of probability measures supported on a
compact set `F_Z ⊆ Z k m`. -/
private theorem exists_weak_cluster_prob_on_compact {k m : ℕ} {F_Z : Set (Z k m)}
    (hFZ : IsCompact F_Z) (πn : ℕ → Measure (Z k m))
    (hprob : ∀ n, IsProbabilityMeasure (πn n)) (hcompl : ∀ n, πn n F_Zᶜ = 0) :
    ∃ (π : Measure (Z k m)),
      IsProbabilityMeasure π ∧ π F_Zᶜ = 0 ∧
      ∀ (U : Set (Z k m)), IsOpen U → ∀ (M : ℝ), 0 ≤ M →
        (∀ᶠ n in atTop, πn n U ≤ ENNReal.ofReal M) →
        π U ≤ ENNReal.ofReal M := by
  -- Push πn to E (m + k) via glueMK m k and use PaperLib's compact FiniteMeasure set!
  let e := glueMK m k
  let K_E : Set (E (m + k)) := e '' F_Z
  have hKE_compact : IsCompact K_E := hFZ.image e.continuous
  let ν : ℕ → FiniteMeasure (E (m + k)) := fun n ↦
    ⟨(πn n).map e, letI := hprob n; Measure.isFiniteMeasure_map (πn n) e⟩
  let S_E : Set (FiniteMeasure (E (m + k))) := {μ | μ.mass ≤ 1 ∧ μ K_Eᶜ = 0}
  have hSE_compact : IsCompact S_E :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hKE_compact
  have hν_mem : ∀ n : ℕ, ν n ∈ S_E := fun n ↦ by
    refine ⟨?_, ?_⟩
    · change ((πn n).map e Set.univ).toNNReal ≤ 1
      rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ]
      haveI := hprob n; simp
    · change ((πn n).map e K_Eᶜ).toNNReal = 0
      rw [Measure.map_apply e.continuous.measurable hKE_compact.measurableSet.compl]
      have hpre : e ⁻¹' K_Eᶜ = F_Zᶜ := by
        ext w; simp [K_E, e.injective.mem_set_image]
      rw [hpre, hcompl n]; simp
  obtain ⟨πE_fin, hπE_mem, hcluster⟩ := hSE_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L_filt : Filter ℕ := atTop ⊓ Filter.comap ν (𝓝 πE_fin)
  have hL_neBot : L_filt.NeBot := by
    have hmap' : (Filter.map ν atTop ⊓ 𝓝 πE_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]
    intro hbot
    have h2 : Filter.map ν L_filt = Filter.map ν atTop ⊓ 𝓝 πE_fin := by
      dsimp only [L_filt]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, Filter.map_bot])
  have hL_tendsto : Tendsto ν L_filt (𝓝 πE_fin) := tendsto_comap.mono_left inf_le_right
  have hπE_univ : (πE_fin : Measure (E (m + k))) Set.univ = 1 := by
    have huniv : Tendsto (fun n ↦ ((ν n).mass : ℝ≥0∞)) L_filt (𝓝 (πE_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hconst : (fun n ↦ ((ν n).mass : ℝ≥0∞)) = fun _ ↦ (1 : ℝ≥0∞) := by
      funext n
      rw [FiniteMeasure.ennreal_mass]
      change (πn n).map e Set.univ = 1
      rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ]
      haveI := hprob n; exact measure_univ
    rw [hconst] at huniv
    have heq1 : (πE_fin.mass : ℝ≥0∞) = 1 := tendsto_nhds_unique huniv tendsto_const_nhds
    simpa [FiniteMeasure.ennreal_mass] using heq1
  let π : Measure (Z k m) := (πE_fin : Measure (E (m + k))).map e.symm
  refine ⟨π, ⟨?_⟩, ?_, ?_⟩
  · change (πE_fin : Measure (E (m + k))).map e.symm Set.univ = 1
    rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]
    simpa using hπE_univ
  · have hKE0 : (πE_fin : Measure (E (m + k))) K_Eᶜ = 0 :=
      (FiniteMeasure.null_iff_toMeasure_null πE_fin K_Eᶜ).mp hπE_mem.2
    change (πE_fin : Measure (E (m + k))).map e.symm F_Zᶜ = 0
    rw [Measure.map_apply e.symm.continuous.measurable hFZ.measurableSet.compl]
    have hpre : e.symm ⁻¹' F_Zᶜ = K_Eᶜ := by
      ext y; simp only [Set.mem_preimage, Set.mem_compl_iff, K_E, Set.mem_image]
      constructor
      · rintro hy ⟨w, hw, rfl⟩; exact hy (by simpa using hw)
      · intro hy hsym; exact hy ⟨e.symm y, hsym, e.apply_symm_apply y⟩
    rw [hpre, hKE0]
  · intro U hU M hM hev
    let U_E : Set (E (m + k)) := e.symm ⁻¹' U
    have hUE_open : IsOpen U_E := hU.preimage e.symm.continuous
    have hlimsup : L_filt.limsup (fun n ↦ (ν n : Measure (E (m + k))) U_Eᶜ) ≤
        (πE_fin : Measure (E (m + k))) U_Eᶜ :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
        (isClosed_compl_iff.mpr hUE_open)
    set B : ℝ≥0∞ := ENNReal.ofReal M
    have hevL : ∀ᶠ n in L_filt, (1 : ℝ≥0∞) ≤ B + (ν n : Measure (E (m + k))) U_Eᶜ := by
      refine Filter.Eventually.filter_mono inf_le_left (hev.mono fun n hn ↦ ?_)
      have hmap : (πn n).map e U_E = πn n U := by
        rw [Measure.map_apply e.continuous.measurable hUE_open.measurableSet]
        congr 1; ext w; simp [U_E]
      have huniv_n : (ν n : Measure (E (m + k))) Set.univ = 1 := by
        change (πn n).map e Set.univ = 1
        rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ]
        haveI := hprob n; exact measure_univ
      rw [← huniv_n, ← measure_add_measure_compl (μ := (ν n : Measure (E (m + k)))) hUE_open.measurableSet]
      refine add_le_add_left ?_ _
      change (πn n).map e U_E ≤ B
      rw [hmap]; exact hn
    have h1_le : (1 : ℝ≥0∞) ≤ B + (πE_fin : Measure (E (m + k))) U_Eᶜ := by
      calc (1 : ℝ≥0∞) = L_filt.limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) :=
            (tendsto_const_nhds (f := L_filt) (x := (1 : ℝ≥0∞))).limsup_eq.symm
        _ ≤ L_filt.limsup (fun n ↦ B + (ν n : Measure (E (m + k))) U_Eᶜ) :=
            Filter.limsup_le_limsup hevL
        _ = B + L_filt.limsup (fun n ↦ (ν n : Measure (E (m + k))) U_Eᶜ) := by
            have hcont : Continuous (fun t : ℝ≥0∞ ↦ B + t) :=
              continuous_add.comp (continuous_const.prodMk continuous_id)
            have hmono : Monotone (fun t : ℝ≥0∞ ↦ B + t) := fun _ _ h ↦ add_le_add_right h B
            exact (hmono.map_limsup_of_continuousAt (F := L_filt) _ hcont.continuousAt).symm
        _ ≤ B + (πE_fin : Measure (E (m + k))) U_Eᶜ := add_le_add_right hlimsup B
    rw [← hπE_univ, ← measure_add_measure_compl (μ := (πE_fin : Measure (E (m + k)))) hUE_open.measurableSet] at h1_le
    have hUE_le : (πE_fin : Measure (E (m + k))) U_E ≤ B :=
      (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).mp h1_le
    change (πE_fin : Measure (E (m + k))).map e.symm U ≤ B
    rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet]
    exact hUE_le

/-- Every point `(A, x)` whose section `sectionAt K (rotate Q (graphSubspace A)).1 (Q (glueMK x))`
satisfies `HasUniformFreqCover ... σ C seq a j₀` belongs to `borelSourceTest` whenever
`δ = 2^{-j}` with `j ≥ j₀` (proved via weak compactness / Portmanteau on compact fibers). -/
theorem mem_borelSourceTest_of_uniformFreq {m k : ℕ} (part : RadialDyadicPartition m)
    {K : Set (E (m + k))} (hK : IsCompact K)
    {K' : Set (Z k m)} (hK' : IsCompact K')
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (μ_src : Measure (Z k m))
    {σ : ℝ} (hσ0 : 0 < σ) (hσk : σ < k) {C : ℕ} (hC : 2 ≤ C)
    (seq : AvgSeq) {a : ℝ} {j₀ j : ℕ} (hj : j₀ ≤ j)
    {p : Mat k m × Z k m}
    (hfreq : HasUniformFreqCover
      (sectionAt K (rotate Q (graphSubspace p.1)).1
        (Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k p.2)))
      σ C seq a j₀) :
    let Φ : Z k m → E (m + k) := fun w ↦
      Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k w)
    let K'' : Set (Z k m) := K' ∩ Φ ⁻¹' K
    p ∈ borelSourceTest part K'' μ_src σ C seq a ((2 : ℝ) ^ (-(j : ℤ))) := by
  intro Φ K'' hant hTpos
  set T : ℝ := rawTrace part μ_src (p.1, PA p.1 p.2)
  have hΦ_cont : Continuous Φ :=
    (Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)).continuous.comp
      (glueMK m k).continuous
  have hK''_compact : IsCompact K'' :=
    hK'.inter_right (hK.isClosed.preimage hΦ_cont)
  let F_Z : Set (Z k m) := {w ∈ K'' | PA p.1 w = PA p.1 p.2}
  have hFZ_compact : IsCompact F_Z :=
    hK''_compact.inter_right
      (isClosed_eq (continuous_PA.comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hΦ_dist : ∀ x y : Z k m, dist x y ≤ dist (Φ x) (Φ y) := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm : ‖Φ x - Φ y‖ = ‖glueMK m k (x - y)‖ := by
      dsimp only [Φ]
      rw [← map_sub, ← map_sub]
      exact (orthIso Q).norm_map (glueMK m k (x - y))
    rw [hnorm, Prod.norm_def, max_le_iff]
    constructor
    · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i : Fin k, ‖(x - y).1 i‖ ^ 2 =
          ∑ i : Fin k, ‖(glueMK m k (x - y)) (Fin.natAdd m i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [glueMK]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.image (Fin.natAdd m)) (t := Finset.univ)
        (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _) |>.trans_eq' (by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.natAdd_injective k m h)])
    · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i : Fin m, ‖(x - y).2 i‖ ^ 2 =
          ∑ i : Fin m, ‖(glueMK m k (x - y)) (Fin.castAdd k i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [glueMK]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.image (Fin.castAdd k)) (t := Finset.univ)
        (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _) |>.trans_eq' (by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective m k h)])
  -- For each n : ℕ, construct discrete probability measure π_n on F_Z from active level-n cubes.
  have hactive_fin : ∀ n : ℕ, {q : (Fin k → ℤ) × (Fin m → ℤ) |
      PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube n q))}.Finite := by
    intro n
    have hsub : {q : (Fin k → ℤ) × (Fin m → ℤ) |
        PA p.1 p.2 ∈ PA p.1 '' (K'' ∩ closure (spatialCube n q))} ⊆
        Prod.snd '' {c : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) |
          n ≤ c.1 ∧ c.1 ≤ 1 * n ∧ (K'' ∩ closure (spatialCube c.1 c.2)).Nonempty} := by
      rintro q ⟨w, hw, _⟩
      exact ⟨(n, q), ⟨le_rfl, by omega, ⟨w, hw⟩⟩, rfl⟩
    exact ((finite_admissible_cubes hK''_compact 1 n).image Prod.snd).subset hsub
  let Qn : ℕ → Finset ((Fin k → ℤ) × (Fin m → ℤ)) := fun n ↦ (hactive_fin n).toFinset
  have hw_pick : ∀ (n : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)),
      ∃ w : Z k m, q ∈ Qn n → w ∈ F_Z ∧ w ∈ closure (spatialCube n q) := by
    intro n q
    by_cases hq : q ∈ Qn n
    · have hmem := (hactive_fin n).mem_toFinset.mp hq
      rcases hmem with ⟨w, ⟨hwK, hwcl⟩, hwPA⟩
      exact ⟨w, fun _ ↦ ⟨⟨hwK, hwPA⟩, hwcl⟩⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose wn hwn using hw_pick
  let πn : ℕ → Measure (Z k m) := fun n ↦
    ∑ q ∈ Qn n, ENNReal.ofReal (rawCubeTrace part μ_src n q (p.1, PA p.1 p.2) / T) • Measure.dirac (wn n q)
  have hπn_sum : ∀ n : ℕ, ∑ q ∈ Qn n, rawCubeTrace part μ_src n q (p.1, PA p.1 p.2) = T := by
    intro n
    have htsum := hant.2.2.2.2.1 n
    dsimp only [T]
    rw [← htsum]
    symm
    refine tsum_eq_sum fun q hq ↦ ?_
    have hnot : PA p.1 p.2 ∉ PA p.1 '' (K'' ∩ closure (spatialCube n q)) := by
      intro hmem; exact hq ((hactive_fin n).mem_toFinset.mpr hmem)
    exact hant.2.2.2.1 n q hnot
  have hπn_apply : ∀ (n : ℕ) (s : Set (Z k m)),
      πn n s = ∑ q ∈ Qn n,
        ENNReal.ofReal (rawCubeTrace part μ_src n q (p.1, PA p.1 p.2) / T) * Measure.dirac (wn n q) s := by
    intro n s
    dsimp only [πn]
    induction (Qn n) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]
      rfl
  have hπn_prob : ∀ n : ℕ, IsProbabilityMeasure (πn n) := fun n ↦ ⟨by
    rw [hπn_apply n Set.univ]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ div_nonneg (hant.2.2.1 n q).2 hTpos.le),
      ← Finset.sum_div, hπn_sum n, div_self hTpos.ne', ENNReal.ofReal_one]⟩
  have hπn_compl : ∀ n : ℕ, πn n F_Zᶜ = 0 := fun n ↦ by
    rw [hπn_apply n F_Zᶜ]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hwF : wn n q ∈ F_Z := (hwn n q hq).1
    have h0 : Measure.dirac (wn n q) F_Zᶜ = 0 := by
      rw [Measure.dirac_apply' _ hFZ_compact.measurableSet.compl]
      simp [hwF]
    rw [h0, mul_zero]
  -- Extract a weak cluster point π of (πn) on the compact fiber F_Z!
  obtain ⟨π, hπ_prob, hπ_compl, hπ_port⟩ :=
    exists_weak_cluster_prob_on_compact hFZ_compact πn hπn_prob hπn_compl
  -- Push π forward to F_sec = sectionAt K (rotate Q (graphSubspace p.1)).1 (Φ p.2) via Φ.
  let F_sec : Set (E (m + k)) := sectionAt K (rotate Q (graphSubspace p.1)).1 (Φ p.2)
  let ρ : Measure (E (m + k)) := π.map Φ
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    change π.map Φ Set.univ = 1
    rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ]
    exact measure_univ⟩
  have hρ_compl : ρ F_secᶜ = 0 := by
    have hsub : Φ ⁻¹' F_secᶜ ⊆ F_Zᶜ := by
      intro w hw hwF
      exact hw (chart_fiber_subset_sectionAt K K' Q p.1 p.2 ⟨w, hwF, rfl⟩)
    have hFsec_meas : MeasurableSet F_sec := by
      have hV_cl : IsClosed ((fun v ↦ Φ p.2 + v) '' ((rotate Q (graphSubspace p.1)).1 : Set (E (m + k)))) := by
        have hsub_cl : IsClosed ((rotate Q (graphSubspace p.1)).1 : Set (E (m + k))) :=
          Submodule.isClosed_of_finiteDimensional _
        have heq : (fun v ↦ Φ p.2 + v) '' ((rotate Q (graphSubspace p.1)).1 : Set (E (m + k))) =
            (fun y ↦ y - Φ p.2) ⁻¹' ((rotate Q (graphSubspace p.1)).1 : Set (E (m + k))) := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨v, hv, hy⟩ ↦ by rw [← hy, add_sub_cancel_left]; exact hv,
            fun hy ↦ ⟨y - Φ p.2, hy, add_sub_cancel _ _⟩⟩
        rw [heq]
        exact hsub_cl.preimage (continuous_id.sub continuous_const)
      exact (hK.isClosed.inter hV_cl).measurableSet
    rw [Measure.map_apply hΦ_cont.measurable hFsec_meas.compl]
    exact measure_mono_null hsub hπ_compl
  -- Key Portmanteau comparison: for every N ≥ 1, ENNReal.ofReal (residualTrace / T) ≤ missedProb F_sec ρ σ C N.
  have hres_le_missed : ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T) ≤
        missedProb F_sec ρ σ C N := by
    intro N hN1
    unfold missedProb
    refine le_iInf fun r ↦ le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun ⟨hd_bd, hd_sum⟩ ↦ ?_
    let U_E : Set (E (m + k)) := ⋃ i : Fin r, Metric.ball (c i) (d i / 2)
    let U_Z : Set (Z k m) := Φ ⁻¹' U_E
    have hUE_open : IsOpen U_E := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hUZ_open : IsOpen U_Z := hUE_open.preimage hΦ_cont
    -- For each ball i : Fin r, round d i up to dyadic side 2^{-ji} with N ≤ ji ≤ C * N.
    let ji : Fin r → ℕ := fun i ↦ min (C * N) (max N ⌊-Real.logb 2 (d i)⌋₊)
    have hji_bd : ∀ i : Fin r, N ≤ ji i ∧ ji i ≤ C * N := fun i ↦
      ⟨le_min (by nlinarith) (le_max_left _ _), min_le_left _ _⟩
    have hji_side : ∀ i : Fin r, d i ≤ (2 : ℝ) ^ (-(ji i : ℤ)) ∧ (2 : ℝ) ^ (-(ji i : ℤ)) ≤ 2 * d i := by
      intro i
      have hdi_pos : 0 < d i := lt_of_lt_of_le (by positivity) (hd_bd i).1
      have hlog_lo : (N : ℝ) ≤ -Real.logb 2 (d i) := by
        have h1 : Real.logb 2 (d i) ≤ -(N : ℝ) := by
          calc Real.logb 2 (d i)
              ≤ Real.logb 2 ((2 : ℝ) ^ (-(N : ℤ))) :=
                Real.logb_le_logb_of_le (by norm_num) hdi_pos (hd_bd i).2
            _ = -(N : ℝ) := by
                rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]; simp
        linarith
      have hlog_hi : -Real.logb 2 (d i) ≤ ((C * N : ℕ) : ℝ) := by
        have h1 : -((C * N : ℕ) : ℝ) ≤ Real.logb 2 (d i) := by
          calc -((C * N : ℕ) : ℝ)
              = Real.logb 2 ((2 : ℝ) ^ (-(C * N : ℤ))) := by
                rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
            _ ≤ Real.logb 2 (d i) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) (hd_bd i).1
        linarith
      have hfl_ge : N ≤ ⌊-Real.logb 2 (d i)⌋₊ := Nat.le_floor hlog_lo
      have hfl_le : ⌊-Real.logb 2 (d i)⌋₊ ≤ C * N := Nat.floor_le_of_le hlog_hi
      have hji_eq : ji i = ⌊-Real.logb 2 (d i)⌋₊ := by
        dsimp [ji]; rw [max_eq_right hfl_ge, min_eq_right hfl_le]
      rw [hji_eq]
      have hfl1 : (⌊-Real.logb 2 (d i)⌋₊ : ℝ) ≤ -Real.logb 2 (d i) := Nat.floor_le (by linarith)
      have hfl2 : -Real.logb 2 (d i) < (⌊-Real.logb 2 (d i)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd_eq : d i = (2 : ℝ) ^ (Real.logb 2 (d i)) := (Real.rpow_logb (by norm_num) (by norm_num) hdi_pos).symm
      constructor
      · conv_lhs => rw [hd_eq]
        rw [← Real.rpow_intCast (2 : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
      · have h2d : 2 * d i = (2 : ℝ) ^ (Real.logb 2 (d i) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, ← hd_eq, mul_comm]
        rw [h2d, ← Real.rpow_intCast (2 : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
    -- For each ball i, collect all level-(ji i) cubes whose closure meets K'' ∩ Φ⁻¹(ball (c i) (d i / 2)).
    classical
    let pool : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) :=
      (finite_admissible_cubes hK''_compact C N).toFinset
    let Ci : Fin r → Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) := fun i ↦
      pool.filter fun cube ↦
        cube.1 = ji i ∧ (K'' ∩ closure (spatialCube cube.1 cube.2) ∩ Φ ⁻¹' Metric.ball (c i) (d i / 2)).Nonempty
    -- Each Ci i has cardinality ≤ 4^{k + m}!
    have hCi_card : ∀ i : Fin r, ((Ci i).card : ℝ) ≤ (4 : ℝ) ^ (k + m) := by
      intro i
      refine card_cubes_meeting_small_set_le (ji i) (Φ ⁻¹' Metric.ball (c i) (d i / 2)) ?_ (Ci i) ?_
      · intro w hw w' hw'
        have h1 : dist (Φ w) (Φ w') < d i := by
          calc dist (Φ w) (Φ w') ≤ dist (Φ w) (c i) + dist (c i) (Φ w') := dist_triangle _ _ _
            _ < d i / 2 + d i / 2 := add_lt_add (Metric.mem_ball.mp hw)
                (by rw [dist_comm]; exact Metric.mem_ball.mp hw')
            _ = d i := add_halves _
        exact lt_of_le_of_lt (hΦ_dist w w') (lt_of_lt_of_le h1 (hji_side i).1)
      · intro cube hcube
        have hm := (Finset.mem_filter.mp hcube).2
        refine ⟨hm.1, ?_⟩
        obtain ⟨w, ⟨_, hwcl⟩, hwb⟩ := hm.2
        exact ⟨w, hwcl, hwb⟩
    -- Take C_raw = ⋃ i, Ci i, and keep only inclusion-maximal cubes (no strict ancestor in C_raw).
    let C_raw : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) := Finset.univ.biUnion Ci
    let coll : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) :=
      C_raw.filter fun c ↦ ∀ c' ∈ C_raw, c'.1 < c.1 → ¬ spatialCube c.1 c.2 ⊆ spatialCube c'.1 c'.2
    have hcoll_adm : IsAdmissibleCubeColl K'' σ C N coll := by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        have hc_raw := (Finset.mem_filter.mp hc).1
        obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp hc_raw
        have hpool := (Finset.mem_filter.mp hci).1
        exact (finite_admissible_cubes hK''_compact C N).mem_toFinset.mp hpool
      · intro c₁ hc₁ c₂ hc₂ hne
        have h1_raw := (Finset.mem_filter.mp hc₁).1
        have h1_max := (Finset.mem_filter.mp hc₁).2
        have h2_raw := (Finset.mem_filter.mp hc₂).1
        have h2_max := (Finset.mem_filter.mp hc₂).2
        rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
        · rcases spatialCube_disjoint_or_nested hlt.le (q₁ := c₁.2) (q₂ := c₂.2) with hdisj | hsub
          · exact hdisj
          · exact absurd hsub (h2_max c₁ h1_raw hlt)
        · have hq_ne : c₁.2 ≠ c₂.2 := fun hq ↦ hne (Prod.ext heq hq)
          rw [heq]
          exact spatialCube_disjoint hq_ne
        · rcases spatialCube_disjoint_or_nested hgt.le (q₁ := c₂.2) (q₂ := c₁.2) with hdisj | hsub
          · exact hdisj.symm
          · exact absurd hsub (h1_max c₂ h2_raw hgt)
      · have hbiUnion_le : ∑ c ∈ C_raw, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ ≤
            ∑ i : Fin r, ∑ c ∈ Ci i, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ := by
          dsimp only [C_raw]
          induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hsum_un : ∑ c ∈ Ci a ∪ s.biUnion Ci, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ ≤
                ∑ c ∈ Ci a, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ +
                  ∑ c ∈ s.biUnion Ci, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ := by
              have h1 := Finset.sum_union_inter (s₁ := Ci a) (s₂ := s.biUnion Ci)
                (f := fun c : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) ↦ ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ)
              have h2 : 0 ≤ ∑ c ∈ Ci a ∩ s.biUnion Ci, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith
            exact hsum_un.trans (add_le_add_right ih _)
        calc ∑ c ∈ coll, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ
            ≤ ∑ c ∈ C_raw, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
          _ ≤ ∑ i : Fin r, ∑ c ∈ Ci i, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ := hbiUnion_le
          _ ≤ ∑ i : Fin r, (4 : ℝ) ^ (k + m) * ((2 : ℝ) ^ (-(ji i : ℤ))) ^ σ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hconst : ∑ c ∈ Ci i, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ =
                  ((Ci i).card : ℝ) * ((2 : ℝ) ^ (-(ji i : ℤ))) ^ σ := by
                have h1 : ∀ c ∈ Ci i, ((2 : ℝ) ^ (-(c.1 : ℤ))) ^ σ = ((2 : ℝ) ^ (-(ji i : ℤ))) ^ σ :=
                  fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2.1]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
              rw [hconst]
              exact mul_le_mul_of_nonneg_right (hCi_card i) (by positivity)
          _ ≤ ∑ i : Fin r, (4 : ℝ) ^ (k + m) * ((2 : ℝ) ^ (k + 1) * (d i) ^ σ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              gcongr
              have hdi_pos : 0 < d i := lt_of_lt_of_le (by positivity) (hd_bd i).1
              calc ((2 : ℝ) ^ (-(ji i : ℤ))) ^ σ
                  ≤ (2 * d i) ^ σ := Real.rpow_le_rpow (by positivity) (hji_side i).2 hσ0.le
                _ = (2 : ℝ) ^ σ * (d i) ^ σ := Real.mul_rpow (by norm_num) hdi_pos.le
                _ ≤ (2 : ℝ) ^ (k + 1) * (d i) ^ σ := by
                    gcongr
                    rw [← Real.rpow_natCast]
                    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          _ = sec4CubeCostConst k m * ∑ i : Fin r, (d i) ^ σ := by
              unfold sec4CubeCostConst
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ sec4CubeCostConst k m * 1 := by
              have hnn : 0 ≤ sec4CubeCostConst k m := by unfold sec4CubeCostConst; positivity
              exact mul_le_mul_of_nonneg_left hd_sum hnn
          _ = sec4CubeCostConst k m := mul_one _
    -- Every active cube q ∈ Qn n (for n ≥ C * N) with wn n q ∈ U_Z is a descendant of some c ∈ coll!
    have hπn_le_coll : ∀ n ≥ C * N,
        πn n U_Z ≤ ENNReal.ofReal ((∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) / T) := by
      intro n hn
      let Q_in : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := (Qn n).filter fun q ↦ wn n q ∈ U_Z
      have hdesc : ∀ q ∈ Q_in, ∃ c ∈ coll, spatialCube n q ⊆ spatialCube c.1 c.2 := by
        intro q hq
        have hq_act : q ∈ Qn n := (Finset.mem_filter.mp hq).1
        have hw_UZ : wn n q ∈ U_Z := (Finset.mem_filter.mp hq).2
        have hw_FZ : wn n q ∈ F_Z := (hwn n q hq_act).1
        have hw_cl : wn n q ∈ closure (spatialCube n q) := (hwn n q hq_act).2
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw_UZ
        let c₀ : ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) := (ji i, spatialAncestor (ji i) n q)
        have hji_le_n : ji i ≤ n := le_trans (hji_bd i).2 hn
        have hsub0 : spatialCube n q ⊆ spatialCube c₀.1 c₀.2 := spatialCube_subset_ancestor hji_le_n q
        have hw_cl0 : wn n q ∈ closure (spatialCube c₀.1 c₀.2) := closure_mono hsub0 hw_cl
        have hc₀_raw : c₀ ∈ C_raw := by
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨?_, rfl, ⟨wn n q, ⟨hw_FZ.1, hw_cl0⟩, hi⟩⟩⟩
          exact (finite_admissible_cubes hK''_compact C N).mem_toFinset.mpr
            ⟨(hji_bd i).1, (hji_bd i).2, ⟨wn n q, hw_FZ.1, hw_cl0⟩⟩
        -- Pick an ancestor c ∈ C_raw of minimal level containing spatialCube n q.
        let ancs := C_raw.filter fun c ↦ c.1 ≤ n ∧ spatialCube n q ⊆ spatialCube c.1 c.2
        have hancs_ne : ancs.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_raw, hji_le_n, hsub0⟩⟩
        obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image ancs Prod.fst hancs_ne
        have hc_raw : c ∈ C_raw := (Finset.mem_filter.mp hc_mem).1
        have hc_le : c.1 ≤ n := (Finset.mem_filter.mp hc_mem).2.1
        have hc_sub : spatialCube n q ⊆ spatialCube c.1 c.2 := (Finset.mem_filter.mp hc_mem).2.2
        refine ⟨c, Finset.mem_filter.mpr ⟨hc_raw, fun c' hc'_raw hlt hsub' ↦ ?_⟩, hc_sub⟩
        have hc'_anc : c' ∈ ancs := Finset.mem_filter.mpr ⟨hc'_raw, le_trans hlt.le hc_le, hc_sub.trans hsub'⟩
        exact not_lt_of_ge (hc_min c' hc'_anc) hlt
      -- Partition Q_in by the unique c ∈ coll containing spatialCube n q.
      choose f_coll hf_mem hf_sub using hdesc
      have hsum_le : ∑ q ∈ Q_in, rawCubeTrace part μ_src n q (p.1, PA p.1 p.2) ≤
          ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2) := by
        let g : ((Fin k → ℤ) × (Fin m → ℤ)) → ℕ × ((Fin k → ℤ) × (Fin m → ℤ)) :=
          fun q ↦ if hq : q ∈ Q_in then f_coll q hq else (0, (0, 0))
        have hg_maps : ∀ q ∈ Q_in, g q ∈ coll := fun q hq ↦ by simp only [g, dif_pos hq]; exact hf_mem q hq
        rw [← Finset.sum_fiberwise_of_maps_to hg_maps]
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hc_le : c.1 ≤ n := le_trans (hcoll_adm.1 c hc).2.1 hn
        have hn_eq : n = c.1 + (n - c.1) := (Nat.add_sub_cancel' hc_le).symm
        rw [hn_eq]
        refine sum_descendants_rawCubeTrace_le part μ_src hant (n - c.1) c.1 c.2 _ fun q hq ↦ ?_
        have hq_in : q ∈ Q_in := (Finset.mem_filter.mp hq).1
        have hgq : g q = c := (Finset.mem_filter.mp hq).2
        simp only [g, dif_pos hq_in] at hgq
        rw [← hn_eq, ← hgq]
        exact hf_sub q hq_in
      -- Evaluate πn n U_Z = ofReal ((∑ q ∈ Q_in, rawCubeTrace n q) / T).
      have hπn_eval : πn n U_Z =
          ENNReal.ofReal ((∑ q ∈ Q_in, rawCubeTrace part μ_src n q (p.1, PA p.1 p.2)) / T) := by
        rw [hπn_apply n U_Z]
        simp only [Measure.dirac_apply' _ hUZ_open.measurableSet, Set.indicator_apply, Pi.one_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ div_nonneg (hant.2.2.1 n q).2 hTpos.le)]
        dsimp only [Q_in]
        rw [Finset.sum_filter]
      rw [hπn_eval]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsum_le hTpos.le)
    -- Pass to the limit using Portmanteau on the open set U_Z!
    have hπ_UZ_le : π U_Z ≤
        ENNReal.ofReal ((∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) / T) :=
      hπ_port U_Z hUZ_open _ (div_nonneg (Finset.sum_nonneg fun c _ ↦ (hant.2.2.1 c.1 c.2).2) hTpos.le)
        (Filter.eventually_atTop.mpr ⟨C * N, hπn_le_coll⟩)
    -- Hence residualTrace / T ≤ 1 - π U_Z = ρ (F_sec \ U_E)!
    have hsup_ge : ∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2) ≤
        sSup {v : ℝ | ∃ coll' : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))),
          IsAdmissibleCubeColl K'' σ C N coll' ∧
          v = ∑ c ∈ coll', rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)} := by
      refine le_csSup ?_ ⟨coll, hcoll_adm, rfl⟩
      -- Finite set of admissible collections is bounded above!
      let f_adm : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) → ℝ := fun coll' ↦
        ∑ c ∈ coll', rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)
      have hfin_adm : {coll' : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ))) |
          IsAdmissibleCubeColl K'' σ C N coll'}.Finite :=
        (pool.powerset.finite_toSet).subset fun coll' hcoll' ↦
          Finset.mem_powerset.mpr fun c hc ↦
            (finite_admissible_cubes hK''_compact C N).mem_toFinset.mpr (hcoll'.1 c hc)
      refine (hfin_adm.image f_adm).bddAbove.mono ?_
      rintro v ⟨coll', h1, rfl⟩; exact ⟨coll', h1, rfl⟩
    have hres_le : residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T ≤
        1 - (∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) / T := by
      unfold residualTrace
      rw [sub_div, div_self hTpos.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_right hsup_ge hTpos.le) 1
    have hρ_UE : ρ U_E = π U_Z := Measure.map_apply hΦ_cont.measurable hUE_open.measurableSet
    have hρ_diff : ρ (F_sec \ U_E) + ρ U_E = 1 := by
      have h1 : ρ (F_sec \ U_E) = ρ U_Eᶜ := by
        have hsub1 : F_sec \ U_E ⊆ U_Eᶜ := fun _ h ↦ h.2
        have hsub2 : U_Eᶜ ⊆ (F_sec \ U_E) ∪ F_secᶜ := fun y hy ↦ by
          by_cases hF : y ∈ F_sec
          · exact Or.inl ⟨hF, hy⟩
          · exact Or.inr hF
        refine le_antisymm (measure_mono hsub1) ?_
        calc ρ U_Eᶜ ≤ ρ ((F_sec \ U_E) ∪ F_secᶜ) := measure_mono hsub2
          _ ≤ ρ (F_sec \ U_E) + ρ F_secᶜ := measure_union_le _ _
          _ = ρ (F_sec \ U_E) := by rw [hρ_compl, add_zero]
      rw [h1, add_comm, measure_add_measure_compl hUE_open.measurableSet, measure_univ]
    by_cases hneg : residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
    · push Not at hneg
      have hsum_le1 : ENNReal.ofReal (residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T) +
          ENNReal.ofReal ((∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) / T) ≤ 1 := by
        rw [← ENNReal.ofReal_add hneg.le (div_nonneg (Finset.sum_nonneg fun c _ ↦ (hant.2.2.1 c.1 c.2).2) hTpos.le)]
        calc ENNReal.ofReal (residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T +
              (∑ c ∈ coll, rawCubeTrace part μ_src c.1 c.2 (p.1, PA p.1 p.2)) / T)
            ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
          _ = 1 := ENNReal.ofReal_one
      have hadd1 : ENNReal.ofReal (residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T) + π U_Z ≤
          ρ (F_sec \ U_E) + π U_Z := by
        rw [hρ_UE] at hρ_diff
        rw [hρ_diff]
        exact (add_le_add_right hπ_UZ_le _).trans hsum_le1
      exact (ENNReal.add_le_add_iff_right (measure_ne_top π U_Z)).mp hadd1
  -- Finally apply hfreq to ρ at tolerance j ≥ j₀!
  have hfreq_ρ := hfreq ρ hρ_prob hρ_compl j hj
  refine hfreq_ρ.trans (Filter.liminf_le_liminf (Eventually.of_forall fun d ↦ measure_mono ?_))
  rintro N ⟨hN1, hNlt⟩
  refine ⟨hN1, ?_⟩
  have hlt1 : ENNReal.ofReal (residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) :=
    lt_of_le_of_lt (hres_le_missed N hN1) hNlt
  have hlt2 : residualTrace part K'' μ_src σ C N (p.1, PA p.1 p.2) / T < (2 : ℝ) ^ (-(j : ℤ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt1
  exact (div_lt_iff₀ hTpos).mp hlt2

/-- On any family `(ξ, σ)` in the trace domain of `μ_src` (with `μ_src K''ᶜ = 0`), the
antecedent of `borelSourceTest` holds `Γ`-a.e., and `rawTrace`/`rawCubeTrace` agree with
`hTr.trace`/`hTr.cubeTrace`. -/
theorem ae_sourceTestAntecedent_of_trace_domain {k m : ℕ} (part : RadialDyadicPartition m)
    (hTr : FractionalTraceInputs k m part)
    {B_chart R_s R_o θ D B_out : ℝ} (hB : 0 < B_chart) (hRs : 0 < R_s) (hRo : 0 < R_o)
    (hθ0 : 0 ≤ θ) (hθk : θ < k) (hα : 0 < (D + B_out - θ) / 2 - (m : ℝ))
    {K'' : Set (Z k m)} (hK'' : IsCompact K'') (hK''_sub : K'' ⊆ Metric.closedBall 0 R_s)
    (μ_src : Measure (Z k m)) (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ}
    (hnn : 0 ≤ M_μ ∧ 0 ≤ C_μ ∧ 0 ≤ M_ξ ∧ 0 ≤ C_ξ ∧ 0 ≤ M_ν ∧ 0 ≤ C_ν)
    (hμ_supp : μ_src K''ᶜ = 0) (hμ_fin : μ_src univ ≤ ENNReal.ofReal M_μ)
    (hμ_ball : AllScaleBallBound μ_src D C_μ)
    (hξ_supp : ξ (matBox k m B_chart)ᶜ = 0) (hξ_fin : ξ univ ≤ ENNReal.ofReal M_ξ)
    (hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ)
    (hν_supp : ∀ᵐ A ∂ξ, pushPAKernel σ A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      pushPAKernel σ A univ ≤ ENNReal.ofReal M_ν ∧
      AllScaleBallBound (pushPAKernel σ A) B_out C_ν) :
    ∀ᵐ p ∂(jointSpatialMeasure ξ σ),
      SourceTestAntecedent part K'' μ_src p ∧
      rawTrace part μ_src (p.1, PA p.1 p.2) =
        hTr.trace μ_src ξ (pushPAKernel σ) (p.1, PA p.1 p.2) ∧
      ∀ jQ qc, rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
        hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc (p.1, PA p.1 p.2) := by
  have hμ_ball_supp : μ_src (Metric.closedBall 0 R_s)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK''_sub) hμ_supp
  haveI : IsFiniteMeasure μ_src := ⟨lt_of_le_of_lt hμ_fin ENNReal.ofReal_lt_top⟩
  obtain ⟨_, _, htr_l2⟩ := hTr.trace_l2_and_weighted B_chart R_s R_o hB hRs hRo θ D B_out hθ0 hθk hα
  have hhas_out := (htr_l2 μ_src ξ (pushPAKernel σ) M_μ C_μ M_ξ C_ξ M_ν C_ν
    hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2.1 hnn.2.2.2.2.1 hnn.2.2.2.2.2
    hμ_ball_supp hμ_fin hμ_ball hξ_supp hξ_fin hξ_ball hν_supp).2.2
  have hpath_out := hTr.path_measure_on_fiber B_chart R_s R_o hB hRs hRo θ D B_out hθ0 hθk hα
    K'' hK'' hK''_sub μ_src ξ (pushPAKernel σ) C_μ C_ξ C_ν hμ_supp hμ_ball hξ_supp hξ_ball
    (hν_supp.mono fun A hA ↦ ⟨hA.1, hA.2.2⟩)
  -- Pull both a.e. properties back from jointOutputMeasure = map (p ↦ (p.1, PA p.1 p.2)) jointSpatialMeasure.
  have hmap_meas : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  have hpull : ∀ᵐ p ∂(jointSpatialMeasure ξ σ),
      (HasSum (fun j ↦ dyadicBand part j μ_src (fun _ ↦ 1) (p.1, PA p.1 p.2))
        (hTr.trace μ_src ξ (pushPAKernel σ) (p.1, PA p.1 p.2)) ∧
      ∀ jQ qc, HasSum (fun j' ↦ dyadicBand part j' (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2))
        (hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc (p.1, PA p.1 p.2))) ∧
      ((∀ jQ qc, PA p.1 p.2 ∉ PA p.1 '' (K'' ∩ closure (spatialCube jQ qc)) →
        hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc (p.1, PA p.1 p.2) = 0) ∧
      (∀ jQ, ∑' qc, hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc (p.1, PA p.1 p.2) =
        hTr.trace μ_src ξ (pushPAKernel σ) (p.1, PA p.1 p.2))) := by
    have hcomb : ∀ᵐ q ∂(jointOutputMeasure ξ (pushPAKernel σ)),
        (HasSum (fun j ↦ dyadicBand part j μ_src (fun _ ↦ 1) q)
          (hTr.trace μ_src ξ (pushPAKernel σ) q) ∧
        ∀ jQ qc, HasSum (fun j' ↦ dyadicBand part j' (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) q)
          (hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc q)) ∧
        ((∀ jQ qc, q.2 ∉ PA q.1 '' (K'' ∩ closure (spatialCube jQ qc)) →
          hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc q = 0) ∧
        (∀ jQ, ∑' qc, hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc q =
          hTr.trace μ_src ξ (pushPAKernel σ) q)) := by
      filter_upwards [hhas_out, hpath_out] with q h1 h2
      exact ⟨h1, h2.1, h2.2.1⟩
    rw [jointOutputMeasure_eq_map_jointSpatialMeasure] at hcomb
    exact ae_of_ae_map hmap_meas.aemeasurable hcomb
  filter_upwards [hpull] with p ⟨⟨hsum_tr, hsum_cube⟩, hzero, htsum_eq⟩
  have hraw_tr : rawTrace part μ_src (p.1, PA p.1 p.2) =
      hTr.trace μ_src ξ (pushPAKernel σ) (p.1, PA p.1 p.2) := hsum_tr.tsum_eq
  have hraw_cube : ∀ jQ qc, rawCubeTrace part μ_src jQ qc (p.1, PA p.1 p.2) =
      hTr.cubeTrace μ_src ξ (pushPAKernel σ) jQ qc (p.1, PA p.1 p.2) := fun jQ qc ↦
    (hsum_cube jQ qc).tsum_eq
  refine ⟨⟨hsum_tr.summable, hraw_tr ▸ hTr.trace_nonneg _ _ _ _,
    fun jQ qc ↦ ⟨(hsum_cube jQ qc).summable, hraw_cube jQ qc ▸ hTr.cubeTrace_nonneg _ _ _ _ _ _⟩,
    fun jQ qc hnot ↦ by rw [hraw_cube]; exact hzero jQ qc hnot,
    fun jQ ↦ by simp_rw [hraw_cube, hraw_tr]; exact htsum_eq jQ,
    fun jQ qc ch hch ↦ ?_⟩, hraw_tr, hraw_cube⟩
  -- Tree additivity: rawCubeTrace jQ qc = ∑ q' ∈ ch, rawCubeTrace (jQ + 1) q'.
  have hband_add : ∀ j' : ℕ,
      dyadicBand part j' (μ_src.restrict (spatialCube jQ qc)) (fun _ ↦ 1) (p.1, PA p.1 p.2) =
        ∑ q' ∈ ch, dyadicBand part j' (μ_src.restrict (spatialCube (jQ + 1) q')) (fun _ ↦ 1) (p.1, PA p.1 p.2) := by
    intro j'
    unfold dyadicBand
    rw [hch]
    have hdisj : (ch : Set ((Fin k → ℤ) × (Fin m → ℤ))).PairwiseDisjoint (fun q' ↦ spatialCube (jQ + 1) q') :=
      fun q₁ _ q₂ _ hne ↦ spatialCube_disjoint hne
    have hmeas_q : ∀ q' ∈ ch, MeasurableSet (spatialCube (jQ + 1) q') := fun q' _ ↦
      measurableSet_spatialCube (jQ + 1) q'
    have hint_q : ∀ q' ∈ ch, IntegrableOn (fun x : Z k m ↦ (1 : ℝ) * part.kernel j' (PA p.1 p.2 - PA p.1 x))
        (spatialCube (jQ + 1) q') μ_src := by
      intro q' _
      obtain ⟨C, _, hC⟩ := part.decay 0 0
      refine Integrable.mono' (integrable_const (C * ((2 : ℝ) ^ (-(j' : ℤ))) ^ (-(m : ℝ)))) ?_ ?_
      · exact ((part.smooth j').continuous.comp
          (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id))) |>.const_mul _).aestronglyMeasurable
      · refine Eventually.of_forall fun x ↦ ?_
        have h1 := hC j' (PA p.1 p.2 - PA p.1 x)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        simpa [Real.norm_eq_abs] using h1
    exact MeasureTheory.integral_biUnion_finset ch hmeas_q hdisj hint_q
  unfold rawCubeTrace
  simp_rw [hband_add]
  exact Summable.tsum_finsetSum fun q' _ ↦ (hsum_cube (jQ + 1) q').summable

end SparseCovers
