-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec4Setup

/-!
# Section 4: Common late scale and ordered trace bound (`Sec4CommonScale`)

Bundles the Section 4 chart context (`Sec4ChartCtx`), defines bounded families (`FamilyWithBound`)
and the universal comparison event (`(4.3)`), and proves `sec4_common_scale_and_ordered_trace`:
assuming `(4.3)` fails at `(M, r)`, extracts a common `r`-cell bin classification, `N_*` families,
and a common late scale `N` + mesh record with average mass `w ≥ c_w r^v` and ordered trace
bound `(4.4)` inherited on every further fiberwise restriction.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- Bundled Section 4 parameters and fixed compact graph chart after countable stability. -/
structure Sec4ChartCtx (m k : ℕ) where
  hm : 1 ≤ m
  hk : 1 ≤ k
  part : RadialDyadicPartition m
  hBand : HigherBandInputs k m part
  hTr : FractionalTraceInputs k m part
  K : Set (E (m + k))
  hK : IsCompact K
  τ : ℝ
  hτ0 : 0 ≤ τ
  hτk : τ < k
  θ : ℝ
  hθ0 : 0 ≤ θ
  hθk : θ < k
  hθ_nonint : θ = 0 ∨ ¬ ∃ z : ℤ, θ = (z : ℝ)
  s : ℝ
  d_0 : ℝ
  d_plus : ℝ
  hτs : (m : ℝ) + τ < s
  hs0 : 0 < s
  hsd0 : s < d_0
  hd0 : d_0 < d_plus
  hdplus : d_plus < 2 * s - (m : ℝ) - θ
  hsθ : (m : ℝ) + θ < s
  β : ℝ
  a : ℝ
  η : ℝ
  hβ_low : 2 * (max 0 (τ - θ) * (((⌊τ⌋₊ + 1 : ℕ) : ℝ) - τ) /
    (2 * (((⌊τ⌋₊ + 1 : ℕ) : ℝ) - τ) + max 0 (τ - θ))) < β
  hβ_high : β < min 2 (s - (m : ℝ) - θ)
  ha_low : (1 : ℝ) / 4 < a
  ha_high : a < (1 : ℝ) / 2
  hη0 : 0 < η
  hv_lt2 : a * (β + η) + η < 2
  hx_lt : max 0 (τ - θ) * (((⌊τ⌋₊ + 1 : ℕ) : ℝ) - τ) /
    (2 * (((⌊τ⌋₊ + 1 : ℕ) : ℝ) - τ) + max 0 (τ - θ)) < β - 2 * (a * (β + η) + η) - η
  σ_rat : ℚ
  hσ_low : τ < (σ_rat : ℝ)
  hσ_high : (σ_rat : ℝ) < min (s - (m : ℝ)) ((⌊τ⌋₊ + 1 : ℕ) : ℝ)
  C_cov : ℕ
  hC_cov : 2 ≤ C_cov
  seq : AvgSeq
  j0_unif : ℕ
  K' : Set (Z k m)
  hK' : IsCompact K'
  hBox : BoxCount K' d_0
  Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ
  B_chart : ℝ
  hB_chart : 0 < B_chart

namespace Sec4ChartCtx

def h {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℝ := ctx.s - (m : ℝ) - ctx.θ
def γ {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℝ := ctx.s - ((m : ℝ) + ctx.d_plus + ctx.θ) / 2
def v {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℝ := ctx.a * (ctx.β + ctx.η) + ctx.η
def qNat {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℕ := ⌊ctx.τ⌋₊ + 1
def z {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℝ := max 0 (ctx.τ - ctx.θ)
def xStar {m k : ℕ} (ctx : Sec4ChartCtx m k) : ℝ :=
  ctx.z * ((ctx.qNat : ℝ) - ctx.τ) / (2 * ((ctx.qNat : ℝ) - ctx.τ) + ctx.z)

/-- Chart embedding `Φ(w) = Q (glueMK m k w)`. -/
def Φ {m k : ℕ} (ctx : Sec4ChartCtx m k) (w : Z k m) : E (m + k) :=
  Matrix.toEuclideanLin (ctx.Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k w)

/-- Compact chart subset `K'' = K' ∩ Φ⁻¹ K`. -/
def K'' {m k : ℕ} (ctx : Sec4ChartCtx m k) : Set (Z k m) :=
  ctx.K' ∩ ctx.Φ ⁻¹' ctx.K

/-- Borel relation `𝒵` of pairs `(A, x)` whose fiber in `K''` has Hausdorff dimension at most `τ`. -/
def Z_borel {m k : ℕ} (ctx : Sec4ChartCtx m k) : Set (Mat k m × Z k m) :=
  {p | p.1 ∈ matBox k m ctx.B_chart ∧ p.2 ∈ ctx.K'' ∧
    dimH {x' ∈ ctx.K'' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal ctx.τ}

/-- Fixed violating chart set `R_fixed`: points in `Z_borel` (so fiber `dimH ≤ τ`) with uniform
frequency cover at `(σ_rat, C_cov, seq, a, j0_unif)`. -/
def R_fixed {m k : ℕ} (ctx : Sec4ChartCtx m k) : Set (Mat k m × Z k m) :=
  {p | p ∈ ctx.Z_borel ∧
    HasUniformFreqCover (sectionAt ctx.K (rotate ctx.Q (graphSubspace p.1)).1 (ctx.Φ p.2))
      (ctx.σ_rat : ℝ) ctx.C_cov ctx.seq ctx.a ctx.j0_unif}

theorem R_fixed_subset_Z_borel {m k : ℕ} (ctx : Sec4ChartCtx m k) :
    ctx.R_fixed ⊆ ctx.Z_borel :=
  fun _ hp ↦ hp.1

/-- A family `(ξ, σ)` on a Borel set `U` with all masses and ball constants bounded by `M : ℕ`. -/
structure FamilyWithBound {m k : ℕ} (ctx : Sec4ChartCtx m k) (M : ℕ)
    (U : Set (Mat k m × Z k m)) where
  ξ : Measure (Mat k m)
  σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)
  hσ_sf : ProbabilityTheory.IsSFiniteKernel σ
  hU : jointSpatialMeasure ξ σ Uᶜ = 0
  hξ_supp : ξ (matBox k m ctx.B_chart)ᶜ = 0
  hξ_mass : ξ univ ≤ ENNReal.ofReal (M : ℝ)
  hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - ctx.θ) (M : ℝ)
  hΓ_mass : jointSpatialMeasure ξ σ univ ≤ ENNReal.ofReal (M : ℝ)
  hσ_supp : ∀ᵐ A ∂ξ, σ A ctx.K''ᶜ = 0 ∧ σ A univ ≤ ENNReal.ofReal (M : ℝ) ∧
    AllScaleBallBound (σ A) ctx.s (M : ℝ)
  hμ_ball : AllScaleBallBound (ξ.bind σ) ctx.s (M : ℝ)
  hν_ball : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ)

attribute [instance] FamilyWithBound.hσ_sf

/-- The bad cell-product event `{q_r * p_r > r^{s + m + β - 2v - η}}` at dyadic scale `r = 2^{-j_r}`. -/
def badProdEvent {m k : ℕ} (ctx : Sec4ChartCtx m k) (M : ℕ) {U : Set (Mat k m × Z k m)}
    (fam : ctx.FamilyWithBound M U) (j_r : ℕ) : Set (Mat k m × Z k m) :=
  let r : ℝ := (2 : ℝ) ^ (-(j_r : ℤ))
  {p | r ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) <
    ((fam.ξ.bind fam.σ) (spatialCube j_r (spatialCell j_r p.2))).toReal *
      ((pushPAKernel fam.σ p.1) (outputCube j_r (outputCell j_r (PA p.1 p.2)))).toReal}

/-- Negation of `(4.3)` (`eq:universal`) at `(M, j_r)`: on every Borel `U` between `R_fixed`
and `Z_borel`, some `FamilyWithBound ctx M U` has bad-event mass at least `r^η`. -/
def UniversalFailsAt {m k : ℕ} (ctx : Sec4ChartCtx m k) (M j_r : ℕ) : Prop :=
  let r : ℝ := (2 : ℝ) ^ (-(j_r : ℤ))
  ∀ U : Set (Mat k m × Z k m), MeasurableSet U → ctx.R_fixed ⊆ U → U ⊆ ctx.Z_borel →
    ∃ fam : ctx.FamilyWithBound M U,
      ENNReal.ofReal (r ^ ctx.η) ≤ jointSpatialMeasure fam.ξ fam.σ (ctx.badProdEvent M fam j_r)

variable {m k M : ℕ}

private abbrev Cell (k m : ℕ) := (Fin k → ℤ) × (Fin m → ℤ)

private abbrev Fam (ctx : Sec4ChartCtx m k) (M : ℕ) :=
  ctx.FamilyWithBound M ctx.Z_borel

private def dy (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

private lemma dy_pos (j : ℕ) : 0 < dy j := by
  unfold dy
  positivity

private lemma dy_le_one (j : ℕ) : dy j ≤ 1 := by
  rw [dy, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private lemma dy_succ (j : ℕ) : dy (j + 1) = dy j / 2 := by
  simp only [dy, zpow_neg, zpow_natCast, pow_succ]
  field_simp

private lemma dy_tendsto : Tendsto dy atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  unfold dy
  simpa only [zpow_neg, zpow_natCast, inv_pow] using h

private lemma dy_rpow_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun j ↦ dy j ^ b) atTop (𝓝 0) := by
  have h := dy_tendsto.rpow_const (Or.inr hb.le)
  simpa only [Real.zero_rpow hb.ne'] using h

private lemma gamma_pos (ctx : Sec4ChartCtx m k) : 0 < ctx.γ := by
  unfold γ
  linarith [ctx.hdplus]

private lemma alpha_pos (ctx : Sec4ChartCtx m k) :
    0 < (ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ) := by
  linarith [ctx.hdplus]

private lemma beta_pos (ctx : Sec4ChartCtx m k) : 0 < ctx.β := by
  have hq : ctx.τ < (ctx.qNat : ℝ) := by
    simpa [qNat] using Nat.lt_floor_add_one ctx.τ
  have hz : 0 ≤ ctx.z := le_max_left _ _
  have hx : 0 ≤ ctx.xStar := by
    unfold xStar
    exact div_nonneg (mul_nonneg hz (sub_nonneg.mpr hq.le))
      (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hq.le)) hz)
  have hh : 2 * ctx.xStar < ctx.β := ctx.hβ_low
  linarith

private lemma sigma_pos (ctx : Sec4ChartCtx m k) : 0 < (ctx.σ_rat : ℝ) :=
  lt_of_le_of_lt ctx.hτ0 ctx.hσ_low

private lemma sigma_lt_k (ctx : Sec4ChartCtx m k) : (ctx.σ_rat : ℝ) < k := by
  have hk : ctx.qNat ≤ k := by
    unfold qNat
    exact Nat.succ_le_of_lt (Nat.floor_lt ctx.hτ0 |>.mpr ctx.hτk)
  exact lt_of_lt_of_le (lt_min_iff.mp ctx.hσ_high).2 (by exact_mod_cast hk)

private lemma choose_A (ctx : Sec4ChartCtx m k) :
    ∃ A : ℕ, 1 < A ∧ 3 < (A : ℝ) * ctx.γ := by
  obtain ⟨A, hA⟩ := exists_nat_gt (max (1 : ℝ) (3 / ctx.γ))
  have h1 := lt_of_le_of_lt (le_max_left _ _) hA
  have h2 := lt_of_le_of_lt (le_max_right _ _) hA
  exact ⟨A, by exact_mod_cast h1, (div_lt_iff₀ (gamma_pos ctx)).mp h2⟩

private lemma choose_mesh_parameters (ctx : Sec4ChartCtx m k) :
    ∃ (L : ℕ) (ε : ℝ), ctx.C_cov < L ∧
      (ctx.C_cov : ℝ) * (ctx.σ_rat : ℝ) + 1 < 2 * (L : ℝ) * ctx.γ ∧
      0 < ε ∧ 4 * ε < min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h := by
  have hg := gamma_pos ctx
  have hh : 0 < ctx.h := by
    unfold h
    linarith [ctx.hsθ]
  have hs : 0 < ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ) :=
    sub_pos.mpr (lt_min_iff.mp ctx.hσ_high).1
  let t := min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h
  have ht : 0 < t := lt_min hs hh
  obtain ⟨L, hL⟩ := exists_nat_gt
    (max (ctx.C_cov : ℝ)
      (((ctx.C_cov : ℝ) * (ctx.σ_rat : ℝ) + 1) / (2 * ctx.γ)))
  have h1 := lt_of_le_of_lt (le_max_left _ _) hL
  have h2 := lt_of_le_of_lt (le_max_right _ _) hL
  have h3 := (div_lt_iff₀ (show 0 < 2 * ctx.γ by positivity)).mp h2
  refine ⟨L, t / 8, by exact_mod_cast h1, ?_, by positivity, ?_⟩
  · linarith
  · change 4 * (t / 8) < t
    linarith

private lemma compact_K'' (ctx : Sec4ChartCtx m k) : IsCompact ctx.K'' := by
  have hc : Continuous ctx.Φ := by
    change Continuous (fun w ↦ orthIso ctx.Q (glueMK m k w))
    exact (orthIso ctx.Q).continuous.comp (glueMK m k).continuous
  exact ctx.hK'.inter_right (ctx.hK.isClosed.preimage hc)

private lemma compact_box (k m : ℕ) (B : ℝ) : IsCompact (matBox k m B) := by
  change IsCompact ({A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ B})
  have he :
      {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ B} =
        Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-B) B)) := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_le]
  rw [he]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurable_Z (ctx : Sec4ChartCtx m k) : MeasurableSet ctx.Z_borel := by
  have h1 := (compact_box k m ctx.B_chart).measurableSet
  have h2 := (compact_K'' ctx).measurableSet
  have h3 := measurableSet_small_fiber_dim (compact_K'' ctx) ctx.hτ0
  exact (h1.preimage measurable_fst).inter ((h2.preimage measurable_snd).inter h3)

private lemma chart_radii (ctx : Sec4ChartCtx m k) :
    ∃ R_s R_o : ℝ, 0 < R_s ∧ 0 < R_o ∧
      ctx.K'' ⊆ Metric.closedBall 0 R_s ∧
      ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
        PA A x ∈ Metric.closedBall 0 R_o := by
  obtain ⟨R, hR⟩ := (compact_K'' ctx).isBounded.subset_closedBall (0 : Z k m)
  have hc := ((compact_box k m ctx.B_chart).prod (compact_K'' ctx)).image continuous_PA
  obtain ⟨S, hS⟩ := hc.isBounded.subset_closedBall (0 : E m)
  refine ⟨max 1 R, max 1 S, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · exact hR.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  · intro A hA x hx
    exact Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hS ⟨(A, x), ⟨hA, hx⟩, rfl⟩)

private def SourceOK (ctx : Sec4ChartCtx m k) (M : ℕ) (μ : Measure (Z k m)) : Prop :=
  μ ctx.K''ᶜ = 0 ∧ μ univ ≤ ENNReal.ofReal (M : ℝ) ∧
    AllScaleBallBound μ ctx.s (M : ℝ)

private lemma source_finite {ctx : Sec4ChartCtx m k} {μ : Measure (Z k m)}
    (hμ : SourceOK ctx M μ) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt hμ.2.1 ENNReal.ofReal_lt_top⟩

private lemma source_mono {ctx : Sec4ChartCtx m k} {μ μ' : Measure (Z k m)}
    (h : μ' ≤ μ) (hμ : SourceOK ctx M μ) : SourceOK ctx M μ' :=
  ⟨measure_mono_null (subset_refl _) (le_zero_iff.mp
    ((h ctx.K''ᶜ).trans hμ.1.le)),
    (h univ).trans hμ.2.1, hμ.2.2.of_le h⟩

private lemma family_source {ctx : Sec4ChartCtx m k} (f : Fam ctx M) :
    SourceOK ctx M (f.ξ.bind f.σ) := by
  have hK := (compact_K'' ctx).measurableSet
  refine ⟨?_, ?_, f.hμ_ball⟩
  · rw [Measure.bind_apply hK.compl f.σ.measurable.aemeasurable]
    calc
      _ = ∫⁻ _A, (0 : ℝ≥0∞) ∂f.ξ := by
        apply lintegral_congr_ae
        filter_upwards [f.hσ_supp] with A hA
        exact hA.1
      _ = 0 := by simp
  · have he : (f.ξ.bind f.σ) univ = jointSpatialMeasure f.ξ f.σ univ := by
      rw [Measure.bind_apply MeasurableSet.univ f.σ.measurable.aemeasurable,
        jointSpatialMeasure_apply _ _ MeasurableSet.univ]
      simp
    rw [he]
    exact f.hΓ_mass

private lemma family_output {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {R_o : ℝ}
    (hRo : ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
      PA A x ∈ Metric.closedBall 0 R_o) :
    ∀ᵐ A ∂f.ξ, pushPAKernel f.σ A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      pushPAKernel f.σ A univ ≤ ENNReal.ofReal (M : ℝ) ∧
      AllScaleBallBound (pushPAKernel f.σ A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ) := by
  have hξ : ∀ᵐ A ∂f.ξ, A ∈ matBox k m ctx.B_chart := ae_iff.mpr f.hξ_supp
  filter_upwards [hξ, f.hσ_supp, f.hν_ball] with A hA hσ hν
  have hm : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨?_, ?_, hν⟩
  · change (f.σ A).map (PA A) (Metric.closedBall 0 R_o)ᶜ = 0
    rw [Measure.map_apply hm measurableSet_closedBall.compl]
    have hsub : PA A ⁻¹' (Metric.closedBall 0 R_o)ᶜ ⊆ ctx.K''ᶜ := by
      intro x hx hxK
      exact hx (hRo A hA x hxK)
    exact measure_mono_null hsub hσ.1
  · change (f.σ A).map (PA A) univ ≤ _
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact hσ.2.1

private lemma trace_domain {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {R_s R_o : ℝ} (hRs : 0 < R_s) (hRo : 0 < R_o)
    (hKs : ctx.K'' ⊆ Metric.closedBall 0 R_s)
    (hKo : ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K'',
      PA A x ∈ Metric.closedBall 0 R_o)
    {μ : Measure (Z k m)} (hμ : SourceOK ctx M μ)
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    (hν : ∀ A, ν A ≤ pushPAKernel f.σ A) :
    InTraceDomain μ f.ξ ν := by
  have h0 : 0 ≤ (M : ℝ) := by positivity
  refine ⟨ctx.B_chart, R_s, R_o, ctx.θ, ctx.s, ctx.s + (m : ℝ) - ctx.d_plus,
    M, M, M, M, M, M, ctx.hB_chart, hRs, hRo, ctx.hθ0, ctx.hθk, alpha_pos ctx,
    h0, h0, h0, h0, h0, h0, measure_mono_null (compl_subset_compl.mpr hKs) hμ.1,
    hμ.2.1, hμ.2.2, f.hξ_supp, f.hξ_mass, f.hξ_ball, ?_⟩
  filter_upwards [family_output f hKo] with A hA
  exact ⟨le_zero_iff.mp (((hν A) _).trans hA.1.le),
    ((hν A) univ).trans hA.2.1, hA.2.2.of_le (hν A)⟩

private def earlier {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val < i.val

private def prefixSource {n : ℕ} (μ : Fin n → Measure (Z k m)) (i : Fin n) :
    Measure (Z k m) :=
  ENNReal.ofReal (1 / (n : ℝ)) • ∑ j ∈ earlier i, μ j

private lemma sum_measure_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (U : Set X) :
    (∑ j ∈ s, μ j) U = ∑ j ∈ s, μ j U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma prefix_apply {n : ℕ} (μ : Fin n → Measure (Z k m)) (i : Fin n)
    (U : Set (Z k m)) :
    prefixSource μ i U =
      ENNReal.ofReal (1 / (n : ℝ)) * ∑ j ∈ earlier i, μ j U := by
  rw [prefixSource, Measure.smul_apply, smul_eq_mul, sum_measure_apply]

private lemma prefix_bound {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → Measure (Z k m))
    (i : Fin n) (U : Set (Z k m)) (b : ℝ≥0∞)
    (hb : ∀ j, μ j U ≤ b) :
    prefixSource μ i U ≤ b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (earlier i).card ≤ n := by
    simpa using Finset.card_le_univ (earlier i)
  have hcr : ((earlier i).card : ℝ) ≤ n := by exact_mod_cast hc
  rw [prefix_apply]
  calc
    _ ≤ ENNReal.ofReal (1 / (n : ℝ)) * ∑ _j ∈ earlier i, b := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hb j) bot_le
    _ = (ENNReal.ofReal (1 / (n : ℝ)) * ((earlier i).card : ℝ≥0∞)) * b := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * b := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_one.mpr
      rw [one_div, inv_mul_le_iff₀ hn', mul_one]
      exact hcr
    _ = b := one_mul _

private lemma prefix_ok {ctx : Sec4ChartCtx m k} {n : ℕ} (hn : 1 ≤ n)
    (μ : Fin n → Measure (Z k m)) (hμ : ∀ j, SourceOK ctx M (μ j)) (i : Fin n) :
    SourceOK ctx M (prefixSource μ i) := by
  refine ⟨le_zero_iff.mp (prefix_bound hn μ i _ 0 fun j ↦ (hμ j).1.le),
    prefix_bound hn μ i _ _ fun j ↦ (hμ j).2.1, ?_⟩
  intro t ht ht1 x
  exact prefix_bound hn μ i _ _ fun j ↦ (hμ j).2.2 t ht ht1 x

private lemma prefix_mono {n : ℕ} {μ μ' : Fin n → Measure (Z k m)}
    (hle : ∀ j, μ' j ≤ μ j) (i : Fin n) :
    prefixSource μ' i ≤ prefixSource μ i := by
  refine Measure.le_iff.mpr fun U _ ↦ ?_
  rw [prefix_apply, prefix_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hle j U) bot_le

private lemma prefix_congr {n : ℕ} {μ μ' : Fin n → Measure (Z k m)}
    (i : Fin n) (he : ∀ j : Fin n, j.val < i.val → μ j = μ' j) :
    prefixSource μ i = prefixSource μ' i := by
  unfold prefixSource
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ he j (Finset.mem_filter.mp hj).2

private def BadMass (ctx : Sec4ChartCtx m k) (M j : ℕ) (f : Fam ctx M) : Prop :=
  ENNReal.ofReal (dy j ^ ctx.η) ≤
    jointSpatialMeasure f.ξ f.σ (ctx.badProdEvent M f j)

private lemma lift_violation {ctx : Sec4ChartCtx m k} {j : ℕ}
    (hf : ctx.UniversalFailsAt M j) (U : Set (Mat k m × Z k m))
    (hU : MeasurableSet U) (hR : ctx.R_fixed ⊆ U) (hZ : U ⊆ ctx.Z_borel) :
    ∃ f : Fam ctx M, BadMass ctx M j f ∧ jointSpatialMeasure f.ξ f.σ Uᶜ = 0 := by
  obtain ⟨f, hbad⟩ := hf U hU hR hZ
  let g : Fam ctx M :=
    ⟨f.ξ, f.σ, f.hσ_sf, measure_mono_null (compl_subset_compl.mpr hZ) f.hU,
      f.hξ_supp, f.hξ_mass, f.hξ_ball, f.hΓ_mass, f.hσ_supp, f.hμ_ball, f.hν_ball⟩
  exact ⟨g, hbad, f.hU⟩

private lemma common_classification {ctx : Sec4ChartCtx m k} {j : ℕ}
    (hf : ctx.UniversalFailsAt M j) {ι : Type*} [Countable ι]
    (code : Fam ctx M → ι) :
    ∃ c : ι, ∀ U : Set (Mat k m × Z k m),
      MeasurableSet U → ctx.R_fixed ⊆ U → U ⊆ ctx.Z_borel →
      ∃ f : Fam ctx M, BadMass ctx M j f ∧
        jointSpatialMeasure f.ξ f.σ Uᶜ = 0 ∧ code f = c := by
  classical
  by_contra h
  have hmiss : ∀ c : ι, ∃ U : Set (Mat k m × Z k m),
      MeasurableSet U ∧ ctx.R_fixed ⊆ U ∧ U ⊆ ctx.Z_borel ∧
      ¬ ∃ f : Fam ctx M, BadMass ctx M j f ∧
        jointSpatialMeasure f.ξ f.σ Uᶜ = 0 ∧ code f = c := by
    intro c
    by_contra hc
    apply h
    refine ⟨c, fun U hU hR hZ ↦ ?_⟩
    by_contra hno
    exact hc ⟨U, hU, hR, hZ, hno⟩
  choose U hU using hmiss
  let V := ctx.Z_borel ∩ ⋂ c, U c
  have hVm : MeasurableSet V :=
    (measurable_Z ctx).inter (MeasurableSet.iInter fun c ↦ (hU c).1)
  have hVr : ctx.R_fixed ⊆ V := by
    intro p hp
    exact ⟨hp.1, mem_iInter.mpr fun c ↦ (hU c).2.1 hp⟩
  obtain ⟨f, hbad, hv⟩ := lift_violation hf V hVm hVr inter_subset_left
  have hsub : V ⊆ U (code f) := inter_subset_right.trans (iInter_subset _ _)
  exact (hU (code f)).2.2.2
    ⟨f, hbad, measure_mono_null (compl_subset_compl.mpr hsub) hv, rfl⟩

private def cellMass {ctx : Sec4ChartCtx m k} (f : Fam ctx M) (j : ℕ)
    (q : Cell k m) : ℝ :=
  ((f.ξ.bind f.σ) (spatialCube j q)).toReal

private lemma cellMass_sum {ctx : Sec4ChartCtx m k} (f : Fam ctx M) (j : ℕ)
    (S : Finset (Cell k m)) :
    ∑ q ∈ S, cellMass f j q ≤ (M : ℝ) := by
  classical
  let μ := f.ξ.bind f.σ
  have hμ : SourceOK ctx M μ := family_source f
  letI : IsFiniteMeasure μ := source_finite hμ
  have hd : Set.Pairwise (↑S : Set (Cell k m))
      (fun a b ↦ Disjoint (spatialCube j a) (spatialCube j b)) := by
    intro a _ b _ hab
    exact spatialCube_disjoint hab
  have he : μ (⋃ q ∈ S, spatialCube j q) = ∑ q ∈ S, μ (spatialCube j q) :=
    measure_biUnion_finset (s := S) (f := spatialCube j) hd
      fun q _ ↦ measurableSet_spatialCube j q
  change ∑ q ∈ S, (μ (spatialCube j q)).toReal ≤ _
  rw [← ENNReal.toReal_sum (fun q _ ↦ measure_ne_top μ _), ← he]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono (subset_univ (⋃ q ∈ S, spatialCube j q))).trans hμ.2.1)
  simpa using hle

private lemma cellMass_outside {ctx : Sec4ChartCtx m k} (f : Fam ctx M) (j : ℕ)
    {q : Cell k m} (hq : q ∉ spatialCell j '' ctx.K') :
    cellMass f j q = 0 := by
  have hsub : spatialCube j q ⊆ ctx.K''ᶜ := by
    intro x hx hxK
    exact hq ⟨x, hxK.1, hx⟩
  unfold cellMass
  rw [measure_mono_null hsub (family_source f).1, ENNReal.toReal_zero]

private def binIndex (t x : ℝ) : ℕ :=
  if x ≤ t then 0 else ⌈x / t⌉₊

private lemma binIndex_zero {t x : ℝ} (ht : 0 < t) (h : binIndex t x = 0) :
    x ≤ t := by
  by_contra hx
  have hxt := lt_of_not_ge hx
  have hx0 : 0 < x := ht.trans hxt
  have hc := Nat.le_ceil (x / t)
  rw [binIndex, if_neg hx] at h
  rw [h, Nat.cast_zero] at hc
  exact (not_le_of_gt (div_pos hx0 ht)) hc

private lemma binIndex_bounds {t x : ℝ} (ht : 0 < t) (h : binIndex t x ≠ 0) :
    0 < (binIndex t x : ℝ) * t ∧
      (binIndex t x : ℝ) * t / 2 ≤ x ∧ x ≤ (binIndex t x : ℝ) * t := by
  have hx : t < x := lt_of_not_ge fun hle ↦ h (by simp [binIndex, hle])
  have hx0 := ht.trans hx
  have hc := Nat.le_ceil (x / t)
  have hc' := Nat.ceil_lt_add_one (div_nonneg hx0.le ht.le)
  have h1 := (div_le_iff₀ ht).mp hc
  have h2 : (⌈x / t⌉₊ : ℝ) * t < x + t := by
    have hh := mul_lt_mul_of_pos_right hc' ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hh
    exact hh
  rw [binIndex, if_neg (not_le.mpr hx)]
  exact ⟨hx0.trans_le h1, by linarith, h1⟩

private def BinBounds {ctx : Sec4ChartCtx m k} (j : ℕ)
    (S : Finset (Cell k m)) (b : Cell k m → ℝ) (f : Fam ctx M) : Prop :=
  ∀ q : Cell k m, if q ∈ S then
    b q / 2 ≤ cellMass f j q ∧ cellMass f j q ≤ b q
  else
    cellMass f j q ≤ dy j ^ ((k + m + 2 : ℕ) : ℝ)

private lemma common_bins {ctx : Sec4ChartCtx m k} {j : ℕ}
    (hf : ctx.UniversalFailsAt M j) :
    ∃ (S : Finset (Cell k m)) (b : Cell k m → ℝ),
      (∀ q ∈ S, 0 < b q) ∧ (∑ q ∈ S, b q ≤ 2 * (M : ℝ)) ∧
      ∀ U : Set (Mat k m × Z k m),
        MeasurableSet U → ctx.R_fixed ⊆ U → U ⊆ ctx.Z_borel →
        ∃ f : Fam ctx M, BadMass ctx M j f ∧
          jointSpatialMeasure f.ξ f.σ Uᶜ = 0 ∧ BinBounds j S b f := by
  classical
  obtain ⟨_, hbox⟩ := ctx.hBox
  have hQ := (hbox j).1
  let Q : Finset (Cell k m) := hQ.toFinset
  let t := dy j ^ ((k + m + 2 : ℕ) : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (dy_pos j) _
  let code : Fam ctx M → (↥Q → ℕ) :=
    fun f q ↦ binIndex t (cellMass f j q.val)
  obtain ⟨c, hc⟩ := common_classification hf code
  let d : Cell k m → ℕ := fun q ↦ if h : q ∈ Q then c ⟨q, h⟩ else 0
  let S := Q.filter fun q ↦ d q ≠ 0
  let b : Cell k m → ℝ := fun q ↦ (d q : ℝ) * t
  have hd (f : Fam ctx M) (hfc : code f = c) (q : Cell k m) (hq : q ∈ Q) :
      d q = binIndex t (cellMass f j q) := by
    have he := congrFun hfc ⟨q, hq⟩
    simp only [d, dif_pos hq]
    exact he.symm
  have hb (f : Fam ctx M) (hfc : code f = c) : BinBounds j S b f := by
    intro q
    by_cases hs : q ∈ S
    · rw [if_pos hs]
      obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hs
      have he := hd f hfc q hq
      rw [he] at hne
      unfold b
      rw [he]
      exact (binIndex_bounds ht hne).2
    · rw [if_neg hs]
      by_cases hq : q ∈ Q
      · have hz : d q = 0 := by
          by_contra hne
          exact hs (Finset.mem_filter.mpr ⟨hq, hne⟩)
        rw [hd f hfc q hq] at hz
        exact binIndex_zero ht hz
      · have hout : q ∉ spatialCell j '' ctx.K' := by
          simpa only [Q, Set.Finite.mem_toFinset] using hq
        rw [cellMass_outside f j hout]
        exact ht.le
  obtain ⟨f₀, _, _, hf₀⟩ :=
    hc ctx.Z_borel (measurable_Z ctx) ctx.R_fixed_subset_Z_borel (subset_refl _)
  refine ⟨S, b, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
    have he := hd f₀ hf₀ q hqQ
    rw [he] at hne
    unfold b
    rw [he]
    exact (binIndex_bounds ht hne).1
  · calc
      ∑ q ∈ S, b q ≤ ∑ q ∈ S, 2 * cellMass f₀ j q := by
        apply Finset.sum_le_sum
        intro q hq
        have hh := hb f₀ hf₀ q
        rw [if_pos hq] at hh
        linarith [hh.1]
      _ = 2 * ∑ q ∈ S, cellMass f₀ j q := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (M : ℝ) := mul_le_mul_of_nonneg_left (cellMass_sum f₀ j S) (by norm_num)
  · intro U hU hR hZ
    obtain ⟨f, hbad, hu, hfc⟩ := hc U hU hR hZ
    exact ⟨f, hbad, hu, hb f hfc⟩

private def testEvent (ctx : Sec4ChartCtx m k) (μ : Measure (Z k m)) (d : ℕ) :
    Set (Mat k m × Z k m) :=
  borelSourceTest ctx.part ctx.K'' μ (ctx.σ_rat : ℝ) ctx.C_cov ctx.seq ctx.a (dy d)

private lemma test_measurable {ctx : Sec4ChartCtx m k} {μ : Measure (Z k m)}
    (hμ : SourceOK ctx M μ) (d : ℕ) : MeasurableSet (testEvent ctx μ d) := by
  letI : IsFiniteMeasure μ := source_finite hμ
  exact measurableSet_borelSourceTest ctx.part (compact_K'' ctx) μ hμ.1
    (ctx.σ_rat : ℝ) ctx.C_cov ctx.seq ctx.a (dy d)

private lemma fixed_subset_test (ctx : Sec4ChartCtx m k) (μ : Measure (Z k m))
    {d : ℕ} (hd : ctx.j0_unif ≤ d) : ctx.R_fixed ⊆ testEvent ctx μ d := by
  intro p hp
  exact mem_borelSourceTest_of_uniformFreq ctx.part ctx.hK ctx.hK' ctx.Q μ
    (sigma_pos ctx) (sigma_lt_k ctx) ctx.hC_cov ctx.seq hd hp.2

private def fullPrefix {ctx : Sec4ChartCtx m k} {n : ℕ}
    (f : Fin n → Fam ctx M) (i : Fin n) : Measure (Z k m) :=
  prefixSource (fun j ↦ (f j).ξ.bind (f j).σ) i

private lemma fullPrefix_ok {ctx : Sec4ChartCtx m k} {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → Fam ctx M) (i : Fin n) : SourceOK ctx M (fullPrefix f i) :=
  prefix_ok hn _ (fun j ↦ family_source (f j)) i

private lemma choose_families {ctx : Sec4ChartCtx m k} {j d n : ℕ}
    (hn : 1 ≤ n) (hd : ctx.j0_unif ≤ d)
    (S : Finset (Cell k m)) (b : Cell k m → ℝ)
    (hsel : ∀ U : Set (Mat k m × Z k m),
      MeasurableSet U → ctx.R_fixed ⊆ U → U ⊆ ctx.Z_borel →
      ∃ f : Fam ctx M, BadMass ctx M j f ∧
        jointSpatialMeasure f.ξ f.σ Uᶜ = 0 ∧ BinBounds j S b f) :
    ∃ f : Fin n → Fam ctx M, ∀ i,
      BadMass ctx M j (f i) ∧ BinBounds j S b (f i) ∧
        jointSpatialMeasure (f i).ξ (f i).σ (testEvent ctx (fullPrefix f i) d)ᶜ = 0 := by
  classical
  obtain ⟨f₀, _, _, _⟩ :=
    hsel ctx.Z_borel (measurable_Z ctx) ctx.R_fixed_subset_Z_borel (subset_refl _)
  let P (f : Fin n → Fam ctx M) (i : Fin n) : Prop :=
    BadMass ctx M j (f i) ∧ BinBounds j S b (f i) ∧
      jointSpatialMeasure (f i).ξ (f i).σ (testEvent ctx (fullPrefix f i) d)ᶜ = 0
  have hstage : ∀ t : ℕ, t ≤ n → ∃ f : Fin n → Fam ctx M,
      ∀ i : Fin n, i.val < t → P f i := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ ↦ f₀, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ t ih =>
      intro ht
      obtain ⟨f, hf⟩ := ih (by omega)
      let i : Fin n := ⟨t, by omega⟩
      let U := ctx.Z_borel ∩ testEvent ctx (fullPrefix f i) d
      have hm : MeasurableSet U :=
        (measurable_Z ctx).inter (test_measurable (fullPrefix_ok hn f i) d)
      have hr : ctx.R_fixed ⊆ U :=
        fun p hp ↦ ⟨hp.1, fixed_subset_test ctx _ hd hp⟩
      obtain ⟨g, hg, hu, hbin⟩ := hsel U hm hr inter_subset_left
      let f' := Function.update f i g
      have hprev (a : Fin n) (ha : a.val < t) : f' a = f a := by
        have hne : a ≠ i := by
          intro he
          subst a
          exact (lt_irrefl t) ha
        exact Function.update_of_ne hne _ _
      have hpref (a : Fin n) (ha : a.val ≤ t) :
          fullPrefix f' a = fullPrefix f a := by
        apply prefix_congr
        intro l hl
        rw [hprev l (lt_of_lt_of_le hl ha)]
      refine ⟨f', fun a ha ↦ ?_⟩
      by_cases halt : a.val < t
      · unfold P
        rw [hpref a halt.le, hprev a halt]
        exact hf a halt
      · have he : a = i := Fin.ext (show a.val = t by omega)
        subst a
        have hfi : f' i = g := Function.update_self _ _ _
        unfold P
        rw [hpref i (le_refl t), hfi]
        exact ⟨hg, hbin, measure_mono_null (compl_subset_compl.mpr inter_subset_right) hu⟩
  obtain ⟨f, hf⟩ := hstage n le_rfl
  exact ⟨f, fun i ↦ hf i i.isLt⟩

private lemma tolerance_exists (ctx : Sec4ChartCtx m k) :
    ∀ᶠ j in atTop, ∃ d : ℕ, ctx.j0_unif ≤ d ∧
      dy d ≤ dy j ^ (ctx.β + ctx.η) ∧
      dy j ^ ctx.v ≤ 2 * dy j ^ ctx.η * dy d ^ ctx.a := by
  have hb := beta_pos ctx
  have he := ctx.hη0
  have ha : 0 < ctx.a := by linarith [ctx.ha_low]
  have hp : 0 < ctx.β + ctx.η := add_pos hb he
  filter_upwards [(dy_rpow_tendsto hp).eventually
    (gt_mem_nhds (dy_pos ctx.j0_unif))] with j hj
  let x := dy j ^ (ctx.β + ctx.η)
  have hx : 0 < x := Real.rpow_pos_of_pos (dy_pos j) _
  have hex : ∃ d : ℕ, dy d ≤ x := by
    obtain ⟨d, hd⟩ := (dy_tendsto.eventually (gt_mem_nhds hx)).exists
    exact ⟨d, hd.le⟩
  let d := Nat.find hex
  have hd : dy d ≤ x := Nat.find_spec hex
  have hanti : Antitone dy := by
    apply antitone_nat_of_succ_le
    intro l
    rw [dy_succ]
    linarith [dy_pos l]
  have hd0 : ctx.j0_unif ≤ d := by
    by_contra h
    have hle := hanti (le_of_not_ge h)
    exact (not_le_of_gt hj) (hle.trans hd)
  have hhalf : x ≤ 2 * dy d := by
    by_cases hdz : d = 0
    · rw [hdz]
      have hx1 : x ≤ 1 :=
        Real.rpow_le_one (dy_pos j).le (dy_le_one j) hp.le
      have hdy : dy 0 = 1 := by simp [dy]
      rw [hdy]
      linarith
    · have hprev : ¬dy (d - 1) ≤ x :=
        Nat.find_min hex (show d - 1 < d by omega)
      have heq : dy d = dy (d - 1) / 2 := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using dy_succ (d - 1)
      rw [heq]
      linarith [lt_of_not_ge hprev]
  have hpow : x ^ ctx.a ≤ 2 * dy d ^ ctx.a := by
    calc
      _ ≤ (2 * dy d) ^ ctx.a := Real.rpow_le_rpow hx.le hhalf ha.le
      _ = (2 : ℝ) ^ ctx.a * dy d ^ ctx.a :=
        Real.mul_rpow (by norm_num) (dy_pos d).le
      _ ≤ 2 * dy d ^ ctx.a := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (dy_pos d).le _)
        calc
          (2 : ℝ) ^ ctx.a ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ctx.ha_high])
          _ = 2 := Real.rpow_one _
  refine ⟨d, hd0, hd, ?_⟩
  have hr := dy_pos j
  rw [v, Real.rpow_add hr, mul_comm ctx.a, Real.rpow_mul hr.le]
  calc
    x ^ ctx.a * dy j ^ ctx.η ≤ (2 * dy d ^ ctx.a) * dy j ^ ctx.η :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le _)
    _ = 2 * dy j ^ ctx.η * dy d ^ ctx.a := by ring

private def spatialToOutput (p : Mat k m × Z k m) : Mat k m × E m :=
  (p.1, PA p.1 p.2)

private lemma measurable_spatialToOutput :
    Measurable (@spatialToOutput m k) :=
  measurable_fst.prodMk continuous_PA.measurable

private def traceValue {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (p : Mat k m × Z k m) : ℝ :=
  ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) (spatialToOutput p)

private lemma traceValue_measurable {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) : Measurable (traceValue f μ) :=
  (ctx.hTr.trace_measurable _ _ _).comp measurable_spatialToOutput

private lemma uniform_trace_l2 (ctx : Sec4ChartCtx m k) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Fam ctx M) (μ : Measure (Z k m)),
      SourceOK ctx M μ →
      ∫⁻ p, ENNReal.ofReal ((traceValue f μ p) ^ 2)
        ∂(jointSpatialMeasure f.ξ f.σ) ≤ ENNReal.ofReal C := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  obtain ⟨C, hC, htr⟩ := ctx.hTr.trace_l2_and_weighted
    ctx.B_chart R_s R_o ctx.hB_chart hRs hRo
    ctx.θ ctx.s (ctx.s + (m : ℝ) - ctx.d_plus)
    ctx.hθ0 ctx.hθk (alpha_pos ctx)
  let C' := C * ((M : ℝ) + M) ^ 2 * ((M : ℝ) + M) * ((M : ℝ) + M)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  refine ⟨C' + 1, by linarith, fun f μ hμ ↦ ?_⟩
  have h0 : 0 ≤ (M : ℝ) := by positivity
  have hbound := (htr μ f.ξ (pushPAKernel f.σ) M M M M M M
    h0 h0 h0 h0 h0 h0 (measure_mono_null (compl_subset_compl.mpr hKs) hμ.1)
    hμ.2.1 hμ.2.2 f.hξ_supp f.hξ_mass f.hξ_ball (family_output f hKo)).1
  have hm : Measurable (fun p ↦
      ENNReal.ofReal ((ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) p) ^ 2)) :=
    ((ctx.hTr.trace_measurable _ _ _).pow_const 2).ennreal_ofReal
  have hmap : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_spatialToOutput
  rw [jointOutputMeasure_eq_map_jointSpatialMeasure,
    lintegral_map hm hmap] at hbound
  exact hbound.trans (ENNReal.ofReal_le_ofReal (show C' ≤ C' + 1 by linarith))

private lemma markov_cut {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → ℝ) (hT : Measurable T) {C y : ℝ} (hy : 0 < y) (hC : 0 < C)
    (hsmall : C * y ≤ 1 / 2)
    (hl2 : ∫⁻ p, ENNReal.ofReal ((T p) ^ 2) ∂μ ≤ ENNReal.ofReal C) :
    μ {p | 1 < y * T p} ≤ ENNReal.ofReal (y / 2) := by
  let D := {p | 1 < y * T p}
  have hm : MeasurableSet D :=
    measurableSet_lt measurable_const (measurable_const.mul hT)
  have hpoint : ∀ p, D.indicator (1 : X → ℝ≥0∞) p ≤
      ENNReal.ofReal (y ^ 2) * ENNReal.ofReal ((T p) ^ 2) := by
    intro p
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.one_le_ofReal.mpr
      change 1 < y * T p at hp
      nlinarith [sq_nonneg (y * T p - 1)]
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  calc
    μ {p | 1 < y * T p} = ∫⁻ p, D.indicator (1 : X → ℝ≥0∞) p ∂μ :=
      (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (y ^ 2) * ENNReal.ofReal ((T p) ^ 2) ∂μ :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (y ^ 2) * ∫⁻ p, ENNReal.ofReal ((T p) ^ 2) ∂μ :=
      lintegral_const_mul _ ((hT.pow_const 2).ennreal_ofReal)
    _ ≤ ENNReal.ofReal (y ^ 2) * ENNReal.ofReal C :=
      mul_le_mul_of_nonneg_left hl2 bot_le
    _ ≤ ENNReal.ofReal (y / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right hsmall hy.le]

private def cutEvent {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (j : ℕ) : Set (Mat k m × Z k m) :=
  ctx.badProdEvent M f j ∩ {p | dy j ^ ctx.η * traceValue f μ p ≤ 1}

private lemma cut_mass {ctx : Sec4ChartCtx m k} {j : ℕ} (f : Fam ctx M)
    (μ : Measure (Z k m)) (hbad : BadMass ctx M j f)
    (hcut : jointSpatialMeasure f.ξ f.σ
      {p | 1 < dy j ^ ctx.η * traceValue f μ p} ≤ ENNReal.ofReal (dy j ^ ctx.η / 2)) :
    dy j ^ ctx.η / 2 ≤ (jointSpatialMeasure f.ξ f.σ (cutEvent f μ j)).toReal := by
  let Γ := jointSpatialMeasure f.ξ f.σ
  let y := dy j ^ ctx.η
  let H := {p | 1 < y * traceValue f μ p}
  have hy : 0 < y := Real.rpow_pos_of_pos (dy_pos j) _
  have hsub : ctx.badProdEvent M f j ⊆ cutEvent f μ j ∪ H := by
    intro p hp
    rcases le_or_gt (y * traceValue f μ p) 1 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr h
  have hfin : Γ (cutEvent f μ j) ≠ ⊤ :=
    (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans f.hΓ_mass)
      ENNReal.ofReal_lt_top).ne
  have hle : ENNReal.ofReal y ≤ Γ (cutEvent f μ j) + ENNReal.ofReal (y / 2) :=
    hbad.trans ((measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl hcut)))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hfin, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy.le,
    ENNReal.toReal_ofReal (by positivity)] at hr
  change y / 2 ≤ (Γ (cutEvent f μ j)).toReal
  linarith

private def captured {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (r : ℝ) (N : ℕ) : Set (Mat k m × E m) :=
  {p | ∃ C : Finset (ℕ × Cell k m),
    IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N C ∧
      ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) p -
        ∑ c ∈ C, ctx.hTr.cubeTrace μ f.ξ (pushPAKernel f.σ) c.1 c.2 p ≤ r ^ ctx.β}

private lemma empty_admissible (ctx : Sec4ChartCtx m k) (N : ℕ) :
    IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  rw [Finset.sum_empty]
  unfold sec4CubeCostConst
  positivity

private lemma captured_of_residual {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) {r δ : ℝ} {N : ℕ} {p : Mat k m × E m}
    (hraw : rawTrace ctx.part μ p = ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) p)
    (hcube : ∀ l q, rawCubeTrace ctx.part μ l q p =
      ctx.hTr.cubeTrace μ f.ξ (pushPAKernel f.σ) l q p)
    (hsmall : δ * rawTrace ctx.part μ p ≤ r ^ ctx.β)
    (hres : residualTrace ctx.part ctx.K'' μ (ctx.σ_rat : ℝ) ctx.C_cov N p <
      δ * rawTrace ctx.part μ p) :
    p ∈ captured f μ r N := by
  classical
  let V : Set ℝ := {v | ∃ C : Finset (ℕ × Cell k m),
    IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N C ∧
      v = ∑ c ∈ C, rawCubeTrace ctx.part μ c.1 c.2 p}
  have hv : V.Nonempty := ⟨0, ∅, empty_admissible ctx N, by simp⟩
  change rawTrace ctx.part μ p - sSup V < δ * rawTrace ctx.part μ p at hres
  by_contra hno
  have hsup : sSup V ≤ rawTrace ctx.part μ p - r ^ ctx.β := by
    apply csSup_le hv
    rintro v ⟨C, hC, rfl⟩
    by_contra hl
    apply hno
    refine ⟨C, hC, ?_⟩
    rw [← hraw]
    simp_rw [← hcube]
    linarith
  linarith

private lemma captured_frequency {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) {j d : ℕ}
    (hδ : dy d ≤ dy j ^ (ctx.β + ctx.η))
    (hμ : SourceOK ctx M μ)
    (htest : jointSpatialMeasure f.ξ f.σ (testEvent ctx μ d)ᶜ = 0) :
    ∀ᵐ p ∂(jointSpatialMeasure f.ξ f.σ), p ∈ cutEvent f μ j →
      ∃ S : Set ℕ, ENNReal.ofReal (dy d ^ ctx.a) ≤
        Filter.liminf (fun l ↦ ctx.seq.lam l S) atTop ∧
        ∀ N ∈ S, spatialToOutput p ∈ captured f μ (dy j) N := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  have h0 : 0 ≤ (M : ℝ) := by positivity
  have hae := ae_sourceTestAntecedent_of_trace_domain ctx.part ctx.hTr
    ctx.hB_chart hRs hRo ctx.hθ0 ctx.hθk (alpha_pos ctx)
    (compact_K'' ctx) hKs μ f.ξ f.σ
    ⟨h0, h0, h0, h0, h0, h0⟩ hμ.1 hμ.2.1 hμ.2.2
    f.hξ_supp f.hξ_mass f.hξ_ball (family_output f hKo)
  have ht : ∀ᵐ p ∂(jointSpatialMeasure f.ξ f.σ), p ∈ testEvent ctx μ d :=
    ae_iff.mpr htest
  filter_upwards [hae, ht] with p hp htp
  intro hcut
  obtain ⟨hant, hraw, hcube⟩ := hp
  let q := spatialToOutput p
  have hnon : 0 ≤ rawTrace ctx.part μ q := hant.2.1
  by_cases hpos : 0 < rawTrace ctx.part μ q
  · let S := {N : ℕ | 1 ≤ N ∧
      residualTrace ctx.part ctx.K'' μ (ctx.σ_rat : ℝ) ctx.C_cov N q <
        dy d * rawTrace ctx.part μ q}
    have hfreq : ENNReal.ofReal (dy d ^ ctx.a) ≤
        Filter.liminf (fun l ↦ ctx.seq.lam l S) atTop :=
      htp hant hpos
    refine ⟨S, hfreq, fun N hN ↦ ?_⟩
    have hmul : dy j ^ ctx.η * rawTrace ctx.part μ q ≤ 1 := by
      change dy j ^ ctx.η * rawTrace ctx.part μ (p.1, PA p.1 p.2) ≤ 1
      rw [hraw]
      exact hcut.2
    have hsmall : dy d * rawTrace ctx.part μ q ≤ dy j ^ ctx.β := by
      calc
        _ ≤ dy j ^ (ctx.β + ctx.η) * rawTrace ctx.part μ q :=
          mul_le_mul_of_nonneg_right hδ hnon
        _ = dy j ^ ctx.β * (dy j ^ ctx.η * rawTrace ctx.part μ q) := by
          rw [Real.rpow_add (dy_pos j), mul_assoc]
        _ ≤ dy j ^ ctx.β * 1 :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (dy_pos j).le _)
        _ = _ := mul_one _
    exact captured_of_residual f μ hraw hcube hsmall hN.2
  · have hz := le_antisymm (le_of_not_gt hpos) hnon
    refine ⟨univ, ?_, fun N _ ↦ ?_⟩
    · have he : (fun l ↦ ctx.seq.lam l univ) = fun _ ↦ (1 : ℝ≥0∞) := by
        funext l
        letI := ctx.seq.isProb l
        exact measure_univ
      rw [he, liminf_const]
      apply ENNReal.ofReal_le_one.mpr
      exact Real.rpow_le_one (dy_pos d).le (dy_le_one d) (by linarith [ctx.ha_low])
    · refine ⟨∅, empty_admissible ctx N, ?_⟩
      rw [Finset.sum_empty, sub_zero]
      change ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) (p.1, PA p.1 p.2) ≤ _
      rw [← hraw]
      change rawTrace ctx.part μ q ≤ _
      rw [hz]
      exact Real.rpow_nonneg (dy_pos j).le _

private def productAt {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) (p : Mat k m × Z k m) : ℝ :=
  cellMass f l (spatialCell l p.2) *
    ((pushPAKernel f.σ p.1) (outputCube l (outputCell l (PA p.1 p.2)))).toReal

private def ready {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (ε : ℝ) (N : ℕ) : Set (Mat k m × Z k m) :=
  {p | ∀ l ≥ N, productAt f l p ≤ dy l ^ (ctx.s + (m : ℝ) - ε)}

private lemma eventually_ready {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂(jointSpatialMeasure f.ξ f.σ), ∀ᶠ N in atTop, p ∈ ready f ε N := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  have h0 : 0 ≤ (M : ℝ) := by positivity
  have hσ : ∀ᵐ A ∂f.ξ, f.σ A (Metric.closedBall 0 R_s)ᶜ = 0 ∧
      AllScaleBallBound (f.σ A) ctx.s (M : ℝ) := by
    filter_upwards [f.hσ_supp] with A hA
    exact ⟨measure_mono_null (compl_subset_compl.mpr hKs) hA.1, hA.2.2⟩
  have hν : ∀ᵐ A ∂f.ξ, pushPAKernel f.σ A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      AllScaleBallBound (pushPAKernel f.σ A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ) := by
    filter_upwards [family_output f hKo] with A hA
    exact ⟨hA.1, hA.2.2⟩
  have hu := unsigned_comparison_of_even_mollifier ctx.part ctx.hBand
    ctx.hB_chart hRs hRo ctx.hθ0 ctx.hθk (gamma_pos ctx) f.ξ f.σ
    h0 h0 h0 h0 h0 f.hξ_supp f.hξ_ball f.hΓ_mass hσ f.hμ_ball hν ε hε
  filter_upwards [hu] with p hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨N, fun n hn l hl ↦ hN l (hn.trans hl)⟩

private def goodEvent {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (j : ℕ) (ε : ℝ) (N : ℕ) :
    Set (Mat k m × Z k m) :=
  cutEvent f μ j ∩ ready f ε N ∩ spatialToOutput ⁻¹' captured f μ (dy j) N

private lemma good_frequency {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) {j d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hδ : dy d ≤ dy j ^ (ctx.β + ctx.η))
    (hμ : SourceOK ctx M μ)
    (htest : jointSpatialMeasure f.ξ f.σ (testEvent ctx μ d)ᶜ = 0) :
    ∀ᵐ p ∂(jointSpatialMeasure f.ξ f.σ), p ∈ cutEvent f μ j →
      ∃ S : Set ℕ, ENNReal.ofReal (dy d ^ ctx.a) ≤
        Filter.liminf (fun l ↦ ctx.seq.lam l S) atTop ∧
        ∀ᶠ N in atTop, N ∈ S → p ∈ goodEvent f μ j ε N := by
  filter_upwards [captured_frequency f μ hδ hμ htest, eventually_ready f hε]
    with p hp hr
  intro hcut
  obtain ⟨S, hS, hcap⟩ := hp hcut
  refine ⟨S, hS, ?_⟩
  filter_upwards [hr] with N hN
  exact fun hn ↦ ⟨⟨hcut, hN⟩, hcap N hn⟩

private lemma finite_sum_measurable {X Y ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [AddCommMonoid Y] [MeasurableAdd₂ Y]
    (s : Finset ι) (g : ι → X → Y) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

private def outputMass {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) (p : Mat k m × Z k m) : ℝ :=
  ((pushPAKernel f.σ p.1) (outputCube l (outputCell l (PA p.1 p.2)))).toReal

private lemma measurable_output_eval {X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (ν : ProbabilityTheory.Kernel A (E m)) (l : ℕ)
    (a : X → A) (c : X → Fin m → ℤ)
    (ha : Measurable a) (hc : Measurable c) :
    Measurable (fun p ↦ (ν (a p) (outputCube l (c p))).toReal) := by
  have hg : Measurable (fun p : A × (Fin m → ℤ) ↦
      (ν p.1 (outputCube l p.2)).toReal) := by
    apply measurable_from_prod_countable_left
    intro q
    exact (ν.measurable_coe (measurableSet_outputCube l q)).ennreal_toReal
  exact hg.comp (ha.prodMk hc)

set_option maxHeartbeats 1600000 in
private lemma measurable_outputMass {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) : Measurable (outputMass f l) := by
  exact measurable_output_eval (pushPAKernel f.σ) l
    (fun p : Mat k m × Z k m ↦ p.1)
    (fun p : Mat k m × Z k m ↦ outputCell l (PA p.1 p.2))
    measurable_fst ((measurable_outputCell l).comp continuous_PA.measurable)

private lemma measurable_cellMass_at {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) :
    Measurable (fun p : Mat k m × Z k m ↦ cellMass f l (spatialCell l p.2)) :=
  (measurable_of_countable (cellMass f l)).comp
    ((measurable_spatialCell l).comp measurable_snd)

private lemma measurable_productAt {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) : Measurable (productAt f l) :=
  (measurable_cellMass_at f l).mul (measurable_outputMass f l)

private lemma measurable_captured {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (r : ℝ) (N : ℕ) :
    MeasurableSet (captured f μ r N) := by
  classical
  let T := ctx.hTr.trace μ f.ξ (pushPAKernel f.σ)
  let F : (ℕ × Cell k m) → Mat k m × E m → ℝ :=
    fun c ↦ ctx.hTr.cubeTrace μ f.ξ (pushPAKernel f.σ) c.1 c.2
  have hT : Measurable T := ctx.hTr.trace_measurable _ _ _
  have hF : ∀ c, Measurable (F c) :=
    fun c ↦ ctx.hTr.cubeTrace_measurable _ _ _ _ _
  have he : captured f μ r N =
      ⋃ C : Finset (ℕ × Cell k m),
        ⋃ (_ : IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N C),
          {p | T p - ∑ c ∈ C, F c p ≤ r ^ ctx.β} := by
    ext p
    simp only [captured, Set.mem_setOf_eq, Set.mem_iUnion, T, F, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun C ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le (hT.sub (finite_sum_measurable C F hF)) measurable_const

private lemma measurable_ready {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (ε : ℝ) (N : ℕ) : MeasurableSet (ready f ε N) := by
  have he : ready f ε N =
      ⋂ l : ℕ, ⋂ (_ : N ≤ l),
        {p | productAt f l p ≤ dy l ^ (ctx.s + (m : ℝ) - ε)} := by
    ext p
    simp only [ready, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_productAt f l) measurable_const

private lemma measurable_goodEvent {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (μ : Measure (Z k m)) (j : ℕ) (ε : ℝ) (N : ℕ) :
    MeasurableSet (cutEvent f μ j) ∧ MeasurableSet (goodEvent f μ j ε N) := by
  have hb : MeasurableSet (ctx.badProdEvent M f j) :=
    measurableSet_lt measurable_const (measurable_productAt f j)
  have hc : MeasurableSet (cutEvent f μ j) :=
    hb.inter (measurableSet_le
      (measurable_const.mul (traceValue_measurable f μ)) measurable_const)
  exact ⟨hc, (hc.inter (measurable_ready f ε N)).inter
    ((measurable_captured f μ (dy j) N).preimage measurable_spatialToOutput)⟩

private lemma frequency_after_cut (seq : AvgSeq) {S T : Set ℕ} {z : ℝ}
    (hz : 0 < z)
    (hs : ENNReal.ofReal z ≤ Filter.liminf (fun l ↦ seq.lam l S) atTop)
    (hst : ∀ᶠ N in atTop, N ∈ S → N ∈ T) :
    ENNReal.ofReal (z / 2) ≤ Filter.liminf (fun l ↦ seq.lam l T) atTop := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hst
  have hsub : S ⊆ ({0} : Set ℕ) ∪ Set.Icc 1 a ∪ T := by
    intro N hN
    by_cases h : a ≤ N
    · exact Or.inr (ha N h hN)
    · left
      by_cases h0 : N = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, by omega⟩
  have hlo : ENNReal.ofReal (3 * z / 4) <
      Filter.liminf (fun l ↦ seq.lam l S) atTop := by
    apply lt_of_lt_of_le _ hs
    exact (ENNReal.ofReal_lt_ofReal_iff hz).2 (by linarith)
  have hv := (seq.vanish a).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < z / 4 by positivity)))
  have hev : ∀ᶠ l in atTop, ENNReal.ofReal (z / 2) ≤ seq.lam l T := by
    filter_upwards [eventually_lt_of_lt_liminf hlo, hv] with l hl hl'
    by_contra h
    have ht := lt_of_not_ge h
    have hle : seq.lam l S ≤ ENNReal.ofReal (3 * z / 4) := by
      calc
        _ ≤ seq.lam l (({0} : Set ℕ) ∪ Set.Icc 1 a ∪ T) := measure_mono hsub
        _ ≤ seq.lam l ({0} ∪ Set.Icc 1 a) + seq.lam l T := measure_union_le _ _
        _ ≤ (seq.lam l {0} + seq.lam l (Set.Icc 1 a)) + seq.lam l T :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ENNReal.ofReal (z / 4) + ENNReal.ofReal (z / 2) := by
          rw [seq.pos_supp l, zero_add]
          exact add_le_add hl'.le ht.le
        _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    exact (not_le_of_gt hl) hle
  exact le_sSup (s := {b : ℝ≥0∞ | ∀ᶠ l in atTop, b ≤ seq.lam l T}) hev

private lemma measurable_mass_sum {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {g : ι → X → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x ↦ ∑' i, g i x) := by
  classical
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ finite_sum_measurable s g hg

private lemma frequency_integral {X : Type*} [MeasurableSpace X]
    (seq : AvgSeq) (μ : Measure X) [IsFiniteMeasure μ]
    (D : Set X) (G : ℕ → Set X)
    (hD : MeasurableSet D) (hG : ∀ N, MeasurableSet (G N))
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hmass : y / 2 ≤ (μ D).toReal)
    (hfreq : ∀ᵐ p ∂μ, p ∈ D →
      ∃ S : Set ℕ, ENNReal.ofReal z ≤ Filter.liminf (fun l ↦ seq.lam l S) atTop ∧
        ∀ᶠ N in atTop, N ∈ S → p ∈ G N) :
    ∀ᶠ l in atTop, ENNReal.ofReal (y * z / 8) <
      ∫⁻ N, μ (G N) ∂(seq.lam l) := by
  classical
  let F : X → ℕ → ℝ≥0∞ := fun p N ↦ (G N).indicator (1 : X → ℝ≥0∞) p
  let W : ℕ → X → ℝ≥0∞ := fun l p ↦ ∫⁻ N, F p N ∂(seq.lam l)
  have hF : Measurable (Function.uncurry F) := by
    apply measurable_from_prod_countable_left
    intro N
    exact measurable_const.indicator (hG N)
  have hW (l : ℕ) : Measurable (W l) := by
    letI := seq.isProb l
    unfold W
    simp_rw [lintegral_countable']
    apply measurable_mass_sum
    intro N
    have hm : Measurable (fun p ↦ F p N) :=
      measurable_const.indicator (hG N)
    first
    | exact hm.mul measurable_const
    | exact measurable_const.mul hm
  have hswap (l : ℕ) :
      (∫⁻ p, W l p ∂μ) = ∫⁻ N, μ (G N) ∂(seq.lam l) := by
    letI := seq.isProb l
    unfold W
    rw [lintegral_lintegral_swap (f := F) hF.aemeasurable]
    apply lintegral_congr
    intro N
    exact lintegral_indicator_one (hG N)
  have hp : ∀ᵐ p ∂μ,
      ENNReal.ofReal (z / 2) * D.indicator (1 : X → ℝ≥0∞) p ≤
        Filter.liminf (fun l ↦ W l p) atTop := by
    filter_upwards [hfreq] with p hp
    by_cases hd : p ∈ D
    · rw [Set.indicator_of_mem hd, Pi.one_apply, mul_one]
      obtain ⟨S, hs, hsg⟩ := hp hd
      let T := {N : ℕ | p ∈ G N}
      have he : (fun l ↦ W l p) = fun l ↦ seq.lam l T := by
        funext l
        have ht : MeasurableSet T := (Set.to_countable T).measurableSet
        rw [← lintegral_indicator_one ht]
        apply lintegral_congr
        intro N
        by_cases h : p ∈ G N
        · simp [F, T, h]
        · simp [F, T, h]
      rw [he]
      exact frequency_after_cut seq hz hs hsg
    · rw [Set.indicator_of_notMem hd, mul_zero]
      exact bot_le
  have hmass' : ENNReal.ofReal (y / 2) ≤ μ D := by
    exact (ENNReal.ofReal_le_ofReal hmass).trans
      (ENNReal.ofReal_toReal (measure_ne_top μ D)).le
  have hfatou : ENNReal.ofReal (y * z / 4) ≤
      Filter.liminf (fun l ↦ ∫⁻ p, W l p ∂μ) atTop := by
    calc
      _ = ENNReal.ofReal (z / 2) * ENNReal.ofReal (y / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (z / 2) * μ D :=
        mul_le_mul_of_nonneg_left hmass' bot_le
      _ = ∫⁻ p, ENNReal.ofReal (z / 2) * D.indicator (1 : X → ℝ≥0∞) p ∂μ := by
        have hInd : Measurable (D.indicator (1 : X → ℝ≥0∞)) :=
          measurable_const.indicator hD
        rw [lintegral_const_mul _ hInd, lintegral_indicator_one hD]
      _ ≤ ∫⁻ p, Filter.liminf (fun l ↦ W l p) atTop ∂μ :=
        lintegral_mono_ae hp
      _ ≤ _ := lintegral_liminf_le hW
  have hlt : ENNReal.ofReal (y * z / 8) < ENNReal.ofReal (y * z / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  have he := eventually_lt_of_lt_liminf (hlt.trans_le hfatou)
  filter_upwards [he] with l hl
  rw [← hswap l]
  exact hl

private lemma common_late_scale {X : Type*} [MeasurableSpace X] {n : ℕ}
    (hn : 1 ≤ n) (seq : AvgSeq) (Γ : Fin n → Measure X)
    (hfin : ∀ i, IsFiniteMeasure (Γ i))
    (D : Fin n → Set X) (G : Fin n → ℕ → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (hG : ∀ i N, MeasurableSet (G i N))
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hmass : ∀ i, y / 2 ≤ (Γ i (D i)).toReal)
    (hfreq : ∀ i, ∀ᵐ p ∂Γ i, p ∈ D i →
      ∃ S : Set ℕ, ENNReal.ofReal z ≤ Filter.liminf (fun l ↦ seq.lam l S) atTop ∧
        ∀ᶠ N in atTop, N ∈ S → p ∈ G i N) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (n : ℝ) * (y * z / 8) ≤ ∑ i : Fin n, (Γ i (G i N)).toReal := by
  classical
  intro N₀
  let H : Fin n → ℕ → Set X := fun i N ↦ if N₀ ≤ N then G i N else ∅
  have hm (i : Fin n) (N : ℕ) : MeasurableSet (H i N) := by
    unfold H
    split
    · exact hG i N
    · exact MeasurableSet.empty
  have hev (i : Fin n) : ∀ᶠ l in atTop,
      ENNReal.ofReal (y * z / 8) < ∫⁻ N, Γ i (H i N) ∂(seq.lam l) := by
    letI := hfin i
    apply frequency_integral seq (Γ i) (D i) (H i) (hD i) (hm i) hy hz (hmass i)
    filter_upwards [hfreq i] with p hp
    intro hd
    obtain ⟨S, hs, hg⟩ := hp hd
    refine ⟨S, hs, ?_⟩
    filter_upwards [hg, eventually_ge_atTop N₀] with N hN hN₀
    simpa only [H, if_pos hN₀] using hN
  obtain ⟨l, hl⟩ := (eventually_all.mpr hev).exists
  letI := seq.isProb l
  let t := y * z / 8
  have ht : 0 < t := by unfold t; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : ENNReal.ofReal ((n : ℝ) * t) <
      ∫⁻ N, ∑ i : Fin n, Γ i (H i N) ∂(seq.lam l) := by
    have hmeas (i : Fin n) : Measurable (fun N ↦ Γ i (H i N)) :=
      measurable_of_countable _
    rw [lintegral_finsetSum Finset.univ (f := fun i N ↦ Γ i (H i N))
      (fun i _ ↦ hmeas i)]
    have he : ENNReal.ofReal ((n : ℝ) * t) =
        ∑ _i : Fin n, ENNReal.ofReal t := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [he]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ENNReal.sum_lt_sum_of_nonempty hne fun i _ ↦ hl i
  by_contra hno
  have hpoint (N : ℕ) : (∑ i : Fin n, Γ i (H i N)) ≤
      ENNReal.ofReal ((n : ℝ) * t) := by
    by_cases hN : N₀ ≤ N
    · have hlt : (∑ i : Fin n, (Γ i (G i N)).toReal) < (n : ℝ) * t :=
        lt_of_not_ge fun h ↦ hno ⟨N, hN, h⟩
      have htop (i : Fin n) : Γ i (G i N) ≠ ⊤ := by
        letI := hfin i
        exact measure_ne_top _ _
      simp only [H, if_pos hN]
      have hne : (∑ i : Fin n, Γ i (G i N)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ htop i
      rw [← ENNReal.ofReal_toReal hne,
        ENNReal.toReal_sum (fun i _ ↦ htop i)]
      exact ENNReal.ofReal_le_ofReal hlt.le
    · simp [H, hN]
  have hle := lintegral_mono (μ := seq.lam l) hpoint
  rw [lintegral_const, measure_univ, mul_one] at hle
  exact (not_le_of_gt hsum) hle

private def BallProfile {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (E' : Set (Mat k m × Z k m)) (hm : MeasurableSet E')
    (N L : ℕ) (Q P : ℕ → ℝ) : Prop :=
  let σ' := restrictSpatialKernel f.σ E' hm
  ∀ l, N ≤ l → l ≤ L * N →
    (∀ x, (f.ξ.bind σ') (Metric.closedBall x (dy l)) ≤ ENNReal.ofReal (Q l)) ∧
    (∀ᵐ A ∂f.ξ, ∀ u, pushPAKernel σ' A (Metric.closedBall u (dy l)) ≤
      ENNReal.ofReal (P l))

private lemma dy_pow_two (n : ℕ) (a : ℝ) :
    dy n ^ a = (2 : ℝ) ^ (-(n : ℝ) * a) := by
  have h : dy n = (2 : ℝ) ^ (-(n : ℝ)) := by
    simpa [dy] using (Real.rpow_intCast (2 : ℝ) (-(n : ℤ))).symm
  rw [h, ← Real.rpow_mul (by norm_num)]

private lemma dy_antitone : Antitone dy := by
  apply antitone_nat_of_succ_le
  intro n
  rw [dy_succ]
  linarith [dy_pos n]

private lemma spatial_mass_le {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (l : ℕ) (q : Cell k m) : cellMass f l q ≤ (M : ℝ) := by
  simpa using cellMass_sum f l {q}

private lemma cube_profile {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    (U : Set (Mat k m × Z k m)) (hm : MeasurableSet U)
    (l : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : ∀ p ∈ U, cellMass f l (spatialCell l p.2) ≤ x ∧
      min (outputMass f l p) ((M : ℝ) + 1) ≤ y) :
    let σ' := restrictSpatialKernel f.σ U hm
    (∀ q, (f.ξ.bind σ') (spatialCube l q) ≤ ENNReal.ofReal x) ∧
    (∀ᵐ A ∂f.ξ, ∀ q, pushPAKernel σ' A (outputCube l q) ≤ ENNReal.ofReal y) := by
  let σ' := restrictSpatialKernel f.σ U hm
  let μ := f.ξ.bind f.σ
  letI : IsFiniteMeasure μ := source_finite (family_source f)
  constructor
  · intro q
    by_cases hq : cellMass f l q ≤ x
    · have hle := bind_restrictSpatialKernel_le f.ξ f.σ U hm (spatialCube l q)
      exact hle.trans ((ENNReal.ofReal_toReal (measure_ne_top μ
        (spatialCube l q))).symm.le.trans (ENNReal.ofReal_le_ofReal hq))
    · let V : Set (Mat k m × Z k m) := Prod.snd ⁻¹' spatialCube l q
      have hv : MeasurableSet V :=
        (measurableSet_spatialCube l q).preimage measurable_snd
      have he : (f.ξ.bind σ') (spatialCube l q) =
          jointSpatialMeasure f.ξ σ' V := by
        rw [Measure.bind_apply (measurableSet_spatialCube l q)
          σ'.measurable.aemeasurable, jointSpatialMeasure_apply _ _ hv]
        rfl
      have hempty : V ∩ U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have heq : spatialCell l p.2 = q := hp.1
        have hh := (hU p hp.2).1
        rw [heq] at hh
        exact hq hh
      change (f.ξ.bind σ') (spatialCube l q) ≤ _
      rw [he]
      unfold σ'
      rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply hv,
        hempty, measure_empty]
      exact bot_le
  · obtain ⟨R_s, R_o, _, _, _, hKo⟩ := chart_radii ctx
    filter_upwards [family_output f hKo] with A hA
    intro q
    let ν := pushPAKernel f.σ A
    have hfin : ν univ ≠ ⊤ :=
      (lt_of_le_of_lt hA.2.1 ENNReal.ofReal_lt_top).ne
    have hfinq : ν (outputCube l q) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _))
        (lt_top_iff_ne_top.mpr hfin)).ne
    have hmass : (ν (outputCube l q)).toReal ≤ (M : ℝ) := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono (subset_univ (outputCube l q))).trans hA.2.1)
      simpa [ν] using hh
    by_cases hq : (ν (outputCube l q)).toReal ≤ y
    · exact (pushPAKernel_restrictSpatialKernel_le f.σ U hm A
        (outputCube l q)).trans
        ((ENNReal.ofReal_toReal hfinq).symm.le.trans (ENNReal.ofReal_le_ofReal hq))
    · have hPA : Measurable (PA A) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      have hempty : PA A ⁻¹' outputCube l q ∩ Prod.mk A ⁻¹' U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have heq : outputCell l (PA A w) = q := hw.1
        have hh := (hU (A, w) hw.2).2
        have he : outputMass f l (A, w) = (ν (outputCube l q)).toReal := by
          simp only [outputMass, ν, heq]
        rw [he, min_eq_left (show (ν (outputCube l q)).toReal ≤
          (M : ℝ) + 1 by linarith)] at hh
        exact hq hh
      change ((f.σ A).restrict (Prod.mk A ⁻¹' U)).map (PA A)
        (outputCube l q) ≤ _
      rw [Measure.map_apply hPA (measurableSet_outputCube l q),
        Measure.restrict_apply (hPA (measurableSet_outputCube l q)),
        hempty, measure_empty]
      exact bot_le

private def meshX (M N : ℕ) (ε : ℝ) (b : ℕ) : ℝ :=
  ((M : ℝ) + 1) * (2 : ℝ) ^ (-(N : ℝ) * ε * (b : ℝ))

private def meshY (M N t : ℕ) (a ε : ℝ) (b : ℕ) : ℝ :=
  ((M : ℝ) + 1) *
    (2 : ℝ) ^ (-(t : ℝ) * a + (N : ℝ) * ε * ((b : ℝ) + 1))

private lemma mesh_bin {N t K L : ℕ} {a ε x y : ℝ}
    (ha : 0 < a) (hε : 0 < ε)
    (hK : (L : ℝ) * a < (K : ℝ) * ε) (ht : t ≤ L * N)
    (hx : x ≤ (M : ℝ)) (hy : 0 ≤ y) (hxy : x * y ≤ dy t ^ a) :
    ∃ b : Fin (K + 1), x ≤ meshX M N ε b.val ∧
      min y ((M : ℝ) + 1) ≤ meshY M N t a ε b.val := by
  classical
  let S := (Finset.univ : Finset (Fin (K + 1))).filter
    fun b ↦ x ≤ meshX M N ε b.val
  have hzero : x ≤ meshX M N ε 0 := by
    simp only [meshX, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    linarith
  have hne : S.Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S Fin.val hne
  refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
  by_cases hlast : b.val = K
  · have htr : (t : ℝ) ≤ (L : ℝ) * N := by exact_mod_cast ht
    have hpow : 1 ≤ (2 : ℝ) ^
        (-(t : ℝ) * a + (N : ℝ) * ε * ((b.val : ℝ) + 1)) := by
      apply Real.one_le_rpow (by norm_num)
      rw [hlast]
      have h1 := mul_le_mul_of_nonneg_right htr ha.le
      have h2 := mul_le_mul_of_nonneg_right hK.le
        (show 0 ≤ (N : ℝ) by positivity)
      have h3 : 0 ≤ (N : ℝ) * ε := by positivity
      linarith
    exact (min_le_right _ _).trans
      (le_mul_of_one_le_right (by positivity) hpow)
  · let c : Fin (K + 1) := ⟨b.val + 1, by omega⟩
    have hnext : meshX M N ε (b.val + 1) < x := by
      by_contra h
      have hc : c ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_of_not_gt h⟩
      have := hmax c hc
      change b.val + 1 ≤ b.val at this
      omega
    have hprod : dy t ^ a ≤
        meshX M N ε (b.val + 1) * meshY M N t a ε b.val := by
      unfold meshX meshY
      rw [Nat.cast_add, Nat.cast_one, mul_mul_mul_comm, ← Real.rpow_add (by norm_num)]
      rw [show -(N : ℝ) * ε * ((b.val : ℝ) + 1) +
          (-(t : ℝ) * a + (N : ℝ) * ε * ((b.val : ℝ) + 1)) =
          -(t : ℝ) * a by ring, dy_pow_two]
      apply le_mul_of_one_le_left (by positivity)
      nlinarith [show 0 ≤ (M : ℝ) by positivity]
    have hxp : 0 < meshX M N ε (b.val + 1) := by
      unfold meshX
      positivity
    apply (min_le_left _ _).trans
    by_contra h
    have hlt := lt_of_not_ge h
    have h1 := mul_lt_mul_of_pos_left hlt hxp
    have h2 := mul_le_mul_of_nonneg_right hnext.le hy
    exact (not_lt_of_ge (hxy.trans hprod)) (h1.trans_le h2)

private lemma mesh_product {N t l D : ℕ} {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hD : a < (D : ℝ) * ε)
    (ht : t ≤ l) (hgap : (l - t) * D ≤ N) (M b : ℕ) :
    meshX M N ε b * meshY M N t a ε b ≤
      (((M : ℝ) + 1) * ((M : ℝ) + 1)) * dy N ^ (-3 * ε) * dy l ^ a := by
  have hgap' : ((l : ℝ) - t) * D ≤ N := by
    have hh : ((l - t : ℕ) : ℝ) * D ≤ N := by exact_mod_cast hgap
    rw [Nat.cast_sub ht] at hh
    exact hh
  have ht' : (t : ℝ) ≤ l := by exact_mod_cast ht
  have h1 := mul_le_mul_of_nonneg_left hD.le (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_right hgap' hε.le
  have h3 : 0 ≤ (N : ℝ) * ε := by positivity
  unfold meshX meshY
  rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), dy_pow_two, dy_pow_two,
    mul_assoc (((M : ℝ) + 1) * ((M : ℝ) + 1)), ← Real.rpow_add (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private lemma mesh_records (ctx : Sec4ChartCtx m k) (M L : ℕ) (hL : ctx.C_cov < L)
    (ε : ℝ) (hε : 0 < ε)
    (hε' : 4 * ε < min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h) :
    ∃ (J : ℕ) (_ : 1 ≤ J) (B : ℝ) (_ : 0 < B),
      ∀ᶠ N in atTop,
        ∃ (R : Fam ctx M → Fin J → Set (Mat k m × Z k m))
          (Q P : Fin J → ℕ → ℝ),
          (∀ f b, MeasurableSet (R f b)) ∧
          (∀ f, ready f ε N ⊆ ⋃ b, R f b) ∧
          (∀ b l, N ≤ l → l ≤ L * N →
            0 ≤ Q b l ∧ 0 ≤ P b l ∧
            Q b l * P b l ≤ B * dy N ^ (-3 * ε) *
              dy l ^ (ctx.s + (m : ℝ) - ε)) ∧
          (∀ f b (U : Set (Mat k m × Z k m)) (hm : MeasurableSet U),
            U ⊆ R f b → BallProfile f U hm N L (Q b) (P b)) := by
  classical
  let a := ctx.s + (m : ℝ) - ε
  have ha : 0 < a := by
    have h := (lt_min_iff.mp hε').1
    unfold a
    linarith [sigma_pos ctx, show 0 ≤ (m : ℝ) by positivity]
  obtain ⟨D, hD⟩ := exists_nat_gt (a / ε)
  obtain ⟨K, hK⟩ := exists_nat_gt ((L : ℝ) * a / ε)
  have hD' : a < (D : ℝ) * ε := (div_lt_iff₀ hε).mp hD
  have hK' : (L : ℝ) * a < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have hD0 : 0 < D := by
    exact_mod_cast (div_pos ha hε).trans hD
  have hL0 : 0 < L := by omega
  obtain ⟨Cs, hCs, hs⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨Co, hCo, ho⟩ := ballBound_of_outputCube_bound (m := m)
  let I := Fin (L * D + 1) → Fin (K + 1)
  let J := Fintype.card I
  let e : I ≃ Fin J := Fintype.equivFin I
  have hJ : 1 ≤ J := Fintype.card_pos
  let B := (Cs * Co) * (((M : ℝ) + 1) * ((M : ℝ) + 1))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨J, hJ, B, hB, Eventually.of_forall fun N ↦ ?_⟩
  let step := N / D + 1
  let T : Fin (L * D + 1) → ℕ := fun i ↦ N + i.val * step
  let idx : ℕ → Fin (L * D + 1) :=
    fun l ↦ ⟨min ((l - N) / step) (L * D), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hstep : 0 < step := Nat.succ_pos _
  have hstepD : N < D * step := by
    have h1 := Nat.mod_lt N hD0
    have h2 := Nat.mod_add_div N D
    unfold step
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hidx (l : ℕ) (hl : N ≤ l) (hl' : l ≤ L * N) :
      T (idx l) ≤ l ∧ (l - T (idx l)) * D ≤ N := by
    have hlt : (l - N) / step < L * D := by
      apply (Nat.div_lt_iff_lt_mul hstep).mpr
      calc
        l - N ≤ L * N := (Nat.sub_le _ _).trans hl'
        _ < L * (D * step) := Nat.mul_lt_mul_of_pos_left hstepD hL0
        _ = L * D * step := (Nat.mul_assoc _ _ _).symm
    have hid : (idx l).val = (l - N) / step := min_eq_left hlt.le
    have hmod := Nat.mod_add_div (l - N) step
    rw [Nat.mul_comm step] at hmod
    have hrem := Nat.mod_lt (l - N) hstep
    have hrem' : (l - N) % step ≤ N / D :=
      Nat.le_of_lt_succ hrem
    unfold T
    rw [hid]
    constructor
    · omega
    · have he : l - (N + (l - N) / step * step) = (l - N) % step := by omega
      rw [he]
      exact (Nat.mul_le_mul_right D hrem').trans (Nat.div_mul_le_self N D)
  let X : Fin J → Fin (L * D + 1) → ℝ :=
    fun b i ↦ meshX M N ε ((e.symm b) i).val
  let Y : Fin J → Fin (L * D + 1) → ℝ :=
    fun b i ↦ meshY M N (T i) a ε ((e.symm b) i).val
  let R : Fam ctx M → Fin J → Set (Mat k m × Z k m) :=
    fun f b ↦ {p | ∀ i : Fin (L * D + 1), T i ≤ L * N →
      cellMass f (T i) (spatialCell (T i) p.2) ≤ X b i ∧
      min (outputMass f (T i) p) ((M : ℝ) + 1) ≤ Y b i}
  let Q : Fin J → ℕ → ℝ := fun b l ↦ Cs * X b (idx l)
  let P : Fin J → ℕ → ℝ := fun b l ↦ Co * Y b (idx l)
  have hX (b : Fin J) (i : Fin (L * D + 1)) : 0 < X b i := by
    unfold X meshX
    positivity
  have hY (b : Fin J) (i : Fin (L * D + 1)) : 0 < Y b i := by
    unfold Y meshY
    positivity
  refine ⟨R, Q, P, ?_, ?_, ?_, ?_⟩
  · intro f b
    have he : R f b =
        ⋂ i : Fin (L * D + 1), ⋂ (_ : T i ≤ L * N),
          {p : Mat k m × Z k m |
            cellMass f (T i) (spatialCell (T i) p.2) ≤ X b i} ∩
          {p | min (outputMass f (T i) p) ((M : ℝ) + 1) ≤ Y b i} := by
      ext p
      simp only [R, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le (measurable_cellMass_at f (T i)) measurable_const).inter
        (measurableSet_le ((measurable_outputMass f (T i)).min measurable_const)
          measurable_const)
  · intro f p hp
    have hbins : ∀ i : Fin (L * D + 1), ∃ b : Fin (K + 1), T i ≤ L * N →
        cellMass f (T i) (spatialCell (T i) p.2) ≤ meshX M N ε b.val ∧
        min (outputMass f (T i) p) ((M : ℝ) + 1) ≤ meshY M N (T i) a ε b.val := by
      intro i
      by_cases hi : T i ≤ L * N
      · have hn : N ≤ T i := Nat.le_add_right _ _
        have hy : 0 ≤ outputMass f (T i) p := ENNReal.toReal_nonneg
        obtain ⟨b, hb⟩ := mesh_bin ha hε hK' hi
          (spatial_mass_le f (T i) (spatialCell (T i) p.2)) hy (hp (T i) hn)
        exact ⟨b, fun _ ↦ hb⟩
      · exact ⟨⟨0, Nat.succ_pos _⟩, fun h ↦ False.elim (hi h)⟩
    choose g hg using hbins
    refine Set.mem_iUnion.mpr ⟨e g, ?_⟩
    intro i hi
    simpa only [X, Y, Equiv.symm_apply_apply] using hg i hi
  · intro b l hl hl'
    obtain ⟨ht, hgap⟩ := hidx l hl hl'
    refine ⟨(mul_pos hCs (hX b (idx l))).le, (mul_pos hCo (hY b (idx l))).le, ?_⟩
    have hprod : X b (idx l) * Y b (idx l) ≤
        (((M : ℝ) + 1) * ((M : ℝ) + 1)) * dy N ^ (-3 * ε) * dy l ^ a :=
      mesh_product ha hε hD' ht hgap M ((e.symm b) (idx l)).val
    change (Cs * X b (idx l)) * (Co * Y b (idx l)) ≤ B * dy N ^ (-3 * ε) * dy l ^ a
    calc
      _ = (Cs * Co) * (X b (idx l) * Y b (idx l)) := by ring
      _ ≤ (Cs * Co) * ((((M : ℝ) + 1) * ((M : ℝ) + 1)) *
          dy N ^ (-3 * ε) * dy l ^ a) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by unfold B; ring
  · intro f b U hm hsub
    let σ' := restrictSpatialKernel f.σ U hm
    intro l hl hl'
    obtain ⟨ht, _⟩ := hidx l hl hl'
    have ht' := ht.trans hl'
    have hc := cube_profile f U hm (T (idx l))
      (hX b (idx l)).le (hY b (idx l)).le
      (fun p hp ↦ hsub hp (idx l) ht')
    have hdy := dy_antitone ht
    constructor
    · intro w
      exact (measure_mono (Metric.closedBall_subset_closedBall hdy)).trans
        (hs (T (idx l)) (f.ξ.bind σ') (X b (idx l)) (hX b (idx l)).le hc.1 w)
    · filter_upwards [hc.2] with A hA
      intro u
      exact (measure_mono (Metric.closedBall_subset_closedBall hdy)).trans
        (ho (T (idx l)) (pushPAKernel σ' A) (Y b (idx l)) (hY b (idx l)).le hA u)

private def restrictionPrefix {ctx : Sec4ChartCtx m k} {n : ℕ}
    (f : Fin n → Fam ctx M) (U : Fin n → Set (Mat k m × Z k m))
    (hm : ∀ i, MeasurableSet (U i)) (i : Fin n) : Measure (Z k m) :=
  prefixSource (fun j ↦ (f j).ξ.bind (restrictSpatialKernel (f j).σ (U j) (hm j))) i

private lemma restrictionPrefix_le {ctx : Sec4ChartCtx m k} {n : ℕ}
    (f : Fin n → Fam ctx M) (U : Fin n → Set (Mat k m × Z k m))
    (hm : ∀ i, MeasurableSet (U i)) (i : Fin n) :
    restrictionPrefix f U hm i ≤ fullPrefix f i :=
  prefix_mono (fun j ↦ bind_restrictSpatialKernel_le (f j).ξ (f j).σ (U j) (hm j)) i

private lemma restrictionPrefix_ball {ctx : Sec4ChartCtx m k} {n N L : ℕ}
    (hn : 1 ≤ n) (f : Fin n → Fam ctx M) (U : Fin n → Set (Mat k m × Z k m))
    (hm : ∀ i, MeasurableSet (U i)) {Q P : ℕ → ℝ}
    (hb : ∀ i, BallProfile (f i) (U i) (hm i) N L Q P) (i : Fin n)
    {l : ℕ} (hl : N ≤ l) (hl' : l ≤ L * N) (x : Z k m) :
    restrictionPrefix f U hm i (Metric.closedBall x (dy l)) ≤ ENNReal.ofReal (Q l) :=
  prefix_bound hn _ i _ _ fun j ↦ (hb j l hl hl').1 x

private lemma cube_square_estimate (ctx : Sec4ChartCtx m k) (M L : ℕ)
    (hL : ctx.C_cov < L) (ε : ℝ) (hε : 0 < ε)
    (hε' : 4 * ε < min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N l : ℕ), N ≤ l → l ≤ ctx.C_cov * N →
      ∀ (f : Fam ctx M) (U : Set (Mat k m × Z k m)) (hm : MeasurableSet U)
        (μ : Measure (Z k m)), SourceOK ctx M μ →
      ∀ (Q P : ℕ → ℝ),
      (∀ t, N ≤ t → t ≤ L * N →
        0 ≤ Q t ∧ 0 ≤ P t ∧
        Q t * P t ≤ B * dy N ^ (-3 * ε) * dy t ^ (ctx.s + (m : ℝ) - ε)) →
      (∀ t, N ≤ t → t ≤ L * N → ∀ x,
        μ (Metric.closedBall x (dy t)) ≤ ENNReal.ofReal (Q t)) →
      BallProfile f U hm N L Q P →
      let ν := pushPAKernel (restrictSpatialKernel f.σ U hm)
      ∫⁻ p, (∑' q, ENNReal.ofReal ((ctx.hTr.cubeTrace μ f.ξ ν l q p) ^ 2))
        ∂(jointOutputMeasure f.ξ ν) ≤
        ENNReal.ofReal (C * ((M : ℝ) * ((M : ℝ) + M) * (B * dy N ^ (-3 * ε)) *
          dy l ^ (ctx.s - (m : ℝ) - ε) +
          ((M : ℝ) + M) ^ 2 * ((M : ℝ) + M) * ((M : ℝ) + M) *
            dy N ^ (2 * (L : ℝ) *
              ((ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ))))) := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  have he : 0 < ctx.s - (m : ℝ) - ctx.θ - ε := by
    have hh := (lt_min_iff.mp hε').2
    unfold h at hh
    linarith
  have hL1 : 1 ≤ L := by omega
  obtain ⟨C, hC, hsq⟩ := ctx.hTr.cube_square_bound
    ctx.B_chart R_s R_o ctx.hB_chart hRs hRo
    ctx.θ ctx.s (ctx.s + (m : ℝ) - ctx.d_plus) ctx.s ε L
    ctx.hθ0 ctx.hθk (alpha_pos ctx) hε he hL1
  refine ⟨C, hC, fun N l hl hl' f U hm μ hμ Q P hqp hq hb ↦ ?_⟩
  let ν := pushPAKernel (restrictSpatialKernel f.σ U hm)
  have hν : ∀ᵐ A ∂f.ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      ν A univ ≤ ENNReal.ofReal (M : ℝ) ∧
      AllScaleBallBound (ν A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ) := by
    filter_upwards [family_output f hKo] with A hA
    have hle : ν A ≤ pushPAKernel f.σ A :=
      pushPAKernel_restrictSpatialKernel_le f.σ U hm A
    exact ⟨le_zero_iff.mp ((hle _).trans hA.1.le),
      (hle _).trans hA.2.1, hA.2.2.of_le hle⟩
  have h0 : 0 ≤ (M : ℝ) := by positivity
  have hK0 : 0 ≤ B * dy N ^ (-3 * ε) :=
    mul_nonneg hB.le (Real.rpow_nonneg (dy_pos N).le _)
  have hll : l ≤ L * N := hl'.trans (Nat.mul_le_mul_right N hL.le)
  apply hsq N l hl hll μ f.ξ ν M M M M M M (B * dy N ^ (-3 * ε)) Q P
    h0 h0 h0 h0 h0 h0 hK0 (measure_mono_null (compl_subset_compl.mpr hKs) hμ.1)
    hμ.2.1 hμ.2.2 f.hξ_supp f.hξ_mass f.hξ_ball hν
  intro t ht ht'
  exact ⟨(hqp t ht ht').1, (hqp t ht ht').2.1, hq t ht ht',
    (hb t ht ht').2, (hqp t ht ht').2.2⟩

private def Envelope (ctx : Sec4ChartCtx m k) (N : ℕ)
    (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m)) (e : ℝ) : Prop :=
  ∃ H : Mat k m × E m → ℝ,
    Integrable H (jointOutputMeasure ξ ν) ∧
    (∫ p, H p ∂(jointOutputMeasure ξ ν)) ≤ e ∧
    ∀ᵐ p ∂(jointOutputMeasure ξ ν), ∀ C : Finset (ℕ × Cell k m),
      IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N C →
      ∑ c ∈ C, ctx.hTr.cubeTrace μ ξ ν c.1 c.2 p ≤ H p

private lemma dy_linear_decay {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * dy N ^ b) atTop (𝓝 0) := by
  let a := b / 2
  have ha : 0 < a := by unfold a; positivity
  let q := ((1 : ℝ) / 2) ^ a
  have hq0 : 0 < q := by unfold q; positivity
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let C := 1 / (1 - q)
  have hC : 0 < C := by unfold C; positivity
  have hCeq : C * (1 - q) = 1 := div_mul_cancel₀ _ (by linarith)
  have hbound (N : ℕ) : ((N : ℝ) + 1) * dy N ^ a ≤ C := by
    induction N with
    | zero =>
      have h1 : 1 ≤ C := by nlinarith
      simpa [dy] using h1
    | succ N ih =>
      have hone := Real.rpow_le_one (dy_pos N).le (dy_le_one N) ha.le
      have he : dy (N + 1) ^ a = dy N ^ a * q := by
        rw [dy_succ, div_eq_mul_one_div,
          Real.mul_rpow (dy_pos N).le (by norm_num)]
      rw [Nat.cast_succ, he]
      calc
        _ = (((N : ℝ) + 1) * dy N ^ a + dy N ^ a) * q := by ring
        _ ≤ (C + 1) * q := mul_le_mul_of_nonneg_right (add_le_add ih hone) hq0.le
        _ ≤ C := by linarith
  have ht : Tendsto (fun N ↦ C * dy N ^ a) atTop (𝓝 0) := by
    simpa using (dy_rpow_tendsto ha).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N ↦ ?_) (fun N ↦ ?_)
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (dy_pos N).le _)
  · have he : b = a + a := by unfold a; ring
    rw [he, Real.rpow_add (dy_pos N), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound N) (Real.rpow_nonneg (dy_pos N).le _)

private lemma level_sum_decay (c : ℕ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    Tendsto (fun N : ℕ ↦ ((c : ℝ) + 1) * K *
      (((N : ℝ) + 1) * dy N ^ b)) atTop (𝓝 0) := by
  simpa using (dy_linear_decay hb).const_mul (((c : ℝ) + 1) * K)

private lemma weighted_square_decay (ctx : Sec4ChartCtx m k) (M L : ℕ)
    (hLg : (ctx.C_cov : ℝ) * (ctx.σ_rat : ℝ) + 1 < 2 * (L : ℝ) * ctx.γ)
    (ε : ℝ) (hε : 0 < ε)
    (hε' : 4 * ε < min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h)
    (B C : ℝ) (hB : 0 < B) (hC : 0 < C) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ N in atTop,
      ∑ l ∈ Finset.Icc N (ctx.C_cov * N),
        dy l ^ (-(ctx.σ_rat : ℝ)) *
          (C * ((M : ℝ) * ((M : ℝ) + M) * (B * dy N ^ (-3 * ε)) *
            dy l ^ (ctx.s - (m : ℝ) - ε) +
            ((M : ℝ) + M) ^ 2 * ((M : ℝ) + M) * ((M : ℝ) + M) *
              dy N ^ (2 * (L : ℝ) *
                ((ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ)))))
        ≤ d := by
  let σ := (ctx.σ_rat : ℝ)
  let u := ctx.s - (m : ℝ) - ε
  let t := 2 * (L : ℝ) *
    ((ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ))
  let b := min (u - σ - 3 * ε) (t - (ctx.C_cov : ℝ) * σ)
  let A := (M : ℝ) * ((M : ℝ) + M) * B
  let D := ((M : ℝ) + M) ^ 2 * ((M : ℝ) + M) * ((M : ℝ) + M)
  let K := C * (A + D)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hσ : 0 < σ := sigma_pos ctx
  have ht : t = 2 * (L : ℝ) * ctx.γ := by unfold t γ; ring
  have hu : 0 < u - σ - 3 * ε := by
    unfold u σ
    linarith [(lt_min_iff.mp hε').1]
  have hb : 0 < b := by
    unfold b
    apply lt_min hu
    rw [ht]
    unfold σ
    linarith
  have hdec := (level_sum_decay ctx.C_cov hb K).eventually (ge_mem_nhds hd)
  filter_upwards [hdec] with N hN
  let I := Finset.Icc N (ctx.C_cov * N)
  have h1 (l : ℕ) (hl : l ∈ I) :
      dy N ^ (-3 * ε) * dy l ^ (u - σ) ≤ dy N ^ b := by
    have hnl : (N : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    have hpos : 0 ≤ u - σ := by linarith
    have hb' : b ≤ u - σ - 3 * ε := min_le_left _ _
    rw [dy_pow_two, dy_pow_two, dy_pow_two, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hnl hpos,
      mul_le_mul_of_nonneg_left hb' (show 0 ≤ (N : ℝ) by positivity)]
  have h2 (l : ℕ) (hl : l ∈ I) :
      dy l ^ (-σ) * dy N ^ t ≤ dy N ^ b := by
    have hl' : (l : ℝ) ≤ (ctx.C_cov : ℝ) * N := by
      exact_mod_cast (Finset.mem_Icc.mp hl).2
    have hb' : b ≤ t - (ctx.C_cov : ℝ) * σ := min_le_right _ _
    rw [dy_pow_two, dy_pow_two, dy_pow_two, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hl' hσ.le,
      mul_le_mul_of_nonneg_left hb' (show 0 ≤ (N : ℝ) by positivity)]
  have hcard : (I.card : ℝ) ≤ ((ctx.C_cov : ℝ) + 1) * ((N : ℝ) + 1) := by
    have hc : I.card ≤ ctx.C_cov * N + 1 := by
      unfold I
      rw [Nat.card_Icc]
      omega
    have hc' : (I.card : ℝ) ≤ (ctx.C_cov : ℝ) * N + 1 := by exact_mod_cast hc
    nlinarith [show 0 ≤ (ctx.C_cov : ℝ) by positivity, show 0 ≤ (N : ℝ) by positivity]
  calc
    _ ≤ ∑ _l ∈ I, K * dy N ^ b := by
      apply Finset.sum_le_sum
      intro l hl
      have he : dy l ^ (u - σ) = dy l ^ u * dy l ^ (-σ) := by
        rw [sub_eq_add_neg, Real.rpow_add (dy_pos l)]
      change dy l ^ (-σ) *
        (C * ((M : ℝ) * ((M : ℝ) + M) * (B * dy N ^ (-3 * ε)) * dy l ^ u +
          D * dy N ^ t)) ≤ K * dy N ^ b
      calc
        _ = C * (A * (dy N ^ (-3 * ε) * dy l ^ (u - σ)) +
            D * (dy l ^ (-σ) * dy N ^ t)) := by
          rw [he]
          unfold A
          ring
        _ ≤ C * (A * dy N ^ b + D * dy N ^ b) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (h1 l hl) hA)
            (mul_le_mul_of_nonneg_left (h2 l hl) hD)) hC.le
        _ = _ := by unfold K; ring
    _ = (I.card : ℝ) * (K * dy N ^ b) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((ctx.C_cov : ℝ) + 1) * ((N : ℝ) + 1)) * (K * dy N ^ b) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hK (Real.rpow_nonneg (dy_pos N).le _))
    _ = ((ctx.C_cov : ℝ) + 1) * K * (((N : ℝ) + 1) * dy N ^ b) := by ring
    _ ≤ d := hN

private lemma weighted_young {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (x : ℝ) :
    x ≤ a * w + (1 / a) * (w⁻¹ * x ^ 2) := by
  have he : (a * w + (1 / a) * (w⁻¹ * x ^ 2)) * (a * w) =
      (a * w) ^ 2 + x ^ 2 := by
    field_simp
    <;> ring
  by_contra h
  have hh := mul_lt_mul_of_pos_right (lt_of_not_ge h) (mul_pos ha hw)
  rw [he] at hh
  nlinarith [sq_nonneg (a * w - x), sq_nonneg (a * w), sq_nonneg x]

private lemma square_majorant {X Q : Type*} [MeasurableSpace X] [Countable Q]
    (μ : Measure X) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ l, 0 < w l) (T : ℕ → Q → X → ℝ)
    (hT : ∀ l q, Measurable (T l q))
    (b : ℕ → ℝ) (hb : ∀ l ∈ I, 0 ≤ b l)
    (hsq : ∀ l ∈ I,
      ∫⁻ p, (∑' q, ENNReal.ofReal ((T l q p) ^ 2)) ∂μ ≤ ENNReal.ofReal (b l))
    {d : ℝ} (hd : 0 < d) (hsum : ∑ l ∈ I, (w l)⁻¹ * b l ≤ d) :
    ∃ F : X → ℝ, Integrable F μ ∧ (∫ p, F p ∂μ) ≤ d ∧
      ∀ᵐ p ∂μ, ∀ C : Finset (ℕ × Q), (∀ c ∈ C, c.1 ∈ I) →
        ∑ c ∈ C, (w c.1)⁻¹ * (T c.1 c.2 p) ^ 2 ≤ F p := by
  classical
  let S : ℕ → X → ℝ≥0∞ := fun l p ↦ ∑' q, ENNReal.ofReal ((T l q p) ^ 2)
  let G : ℕ → X → ℝ≥0∞ := fun l p ↦ ENNReal.ofReal (w l)⁻¹ * S l p
  let F : X → ℝ≥0∞ := fun p ↦ ∑ l ∈ I, G l p
  have hS (l : ℕ) : Measurable (S l) :=
    measurable_mass_sum (g := fun q p ↦ ENNReal.ofReal ((T l q p) ^ 2))
      fun q ↦ ((hT l q).pow_const 2).ennreal_ofReal
  have hG (l : ℕ) : Measurable (G l) := measurable_const.mul (hS l)
  have hF : Measurable F := finite_sum_measurable I G hG
  have hbound : (∫⁻ p, F p ∂μ) ≤ ENNReal.ofReal d := by
    unfold F
    rw [lintegral_finsetSum I (f := G) (fun l _ ↦ hG l)]
    calc
      _ ≤ ∑ l ∈ I, ENNReal.ofReal ((w l)⁻¹ * b l) := by
        apply Finset.sum_le_sum
        intro l hl
        unfold G
        rw [lintegral_const_mul _ (hS l),
          ENNReal.ofReal_mul (inv_nonneg.mpr (hw l).le)]
        exact mul_le_mul_of_nonneg_left (hsq l hl) bot_le
      _ = ENNReal.ofReal (∑ l ∈ I, (w l)⁻¹ * b l) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun l hl ↦ mul_nonneg (inv_nonneg.mpr (hw l).le) (hb l hl))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum
  have hfinite : (∫⁻ p, F p ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  have hae := ae_lt_top' hF.aemeasurable hfinite
  have hi : Integrable (fun p ↦ (F p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfinite
  refine ⟨fun p ↦ (F p).toReal, hi, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hF.ennreal_toReal.aestronglyMeasurable]
    have he : (∫⁻ p, ENNReal.ofReal (F p).toReal ∂μ) = ∫⁻ p, F p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with p hp
      exact ENNReal.ofReal_toReal hp.ne
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans
      (ENNReal.toReal_ofReal hd.le).le
  · filter_upwards [hae] with p hp
    intro C hC
    let V := C.image Prod.snd
    let g : ℕ × Q → ℝ≥0∞ :=
      fun c ↦ ENNReal.ofReal (w c.1)⁻¹ * ENNReal.ofReal ((T c.1 c.2 p) ^ 2)
    have hsub : C ⊆ I ×ˢ V := by
      intro c hc
      exact Finset.mem_product.mpr ⟨hC c hc, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
    have hle : ENNReal.ofReal
        (∑ c ∈ C, (w c.1)⁻¹ * (T c.1 c.2 p) ^ 2) ≤ F p := by
      calc
        _ = ∑ c ∈ C, g c := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun c _ ↦
            mul_nonneg (inv_nonneg.mpr (hw c.1).le) (sq_nonneg _))]
          apply Finset.sum_congr rfl
          intro c _
          exact ENNReal.ofReal_mul (inv_nonneg.mpr (hw c.1).le)
        _ ≤ ∑ c ∈ I ×ˢ V, g c :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ bot_le)
        _ = ∑ l ∈ I, ∑ q ∈ V, g (l, q) := Finset.sum_product _ _ _
        _ ≤ F p := by
          apply Finset.sum_le_sum
          intro l _
          change (∑ q ∈ V, ENNReal.ofReal (w l)⁻¹ *
              ENNReal.ofReal ((T l q p) ^ 2)) ≤ ENNReal.ofReal (w l)⁻¹ * S l p
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ bot_le
          exact ENNReal.sum_le_tsum _
    have hr := ENNReal.toReal_mono hp.ne hle
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun c _ ↦
      mul_nonneg (inv_nonneg.mpr (hw c.1).le) (sq_nonneg _))] at hr
    exact hr

private lemma small_envelope (ctx : Sec4ChartCtx m k) (M L : ℕ)
    (hL : ctx.C_cov < L)
    (hLg : (ctx.C_cov : ℝ) * (ctx.σ_rat : ℝ) + 1 < 2 * (L : ℝ) * ctx.γ)
    (ε : ℝ) (hε : 0 < ε)
    (hε' : 4 * ε < min (ctx.s - (m : ℝ) - (ctx.σ_rat : ℝ)) ctx.h)
    (B : ℝ) (hB : 0 < B) (e : ℝ) (he : 0 < e) :
    ∀ᶠ N in atTop, ∀ (f : Fam ctx M) (U : Set (Mat k m × Z k m))
      (hm : MeasurableSet U) (μ : Measure (Z k m)), SourceOK ctx M μ →
      ∀ (Q P : ℕ → ℝ),
      (∀ t, N ≤ t → t ≤ L * N →
        0 ≤ Q t ∧ 0 ≤ P t ∧
        Q t * P t ≤ B * dy N ^ (-3 * ε) * dy t ^ (ctx.s + (m : ℝ) - ε)) →
      (∀ t, N ≤ t → t ≤ L * N → ∀ x,
        μ (Metric.closedBall x (dy t)) ≤ ENNReal.ofReal (Q t)) →
      BallProfile f U hm N L Q P →
      Envelope ctx N μ f.ξ (pushPAKernel (restrictSpatialKernel f.σ U hm)) e := by
  obtain ⟨C, hC, hsq⟩ := cube_square_estimate ctx M L hL ε hε hε' B hB
  let c := sec4CubeCostConst k m
  have hc : 0 < c := by unfold c sec4CubeCostConst; positivity
  let a := e / (2 * c * ((M : ℝ) + 1))
  have ha : 0 < a := by unfold a; positivity
  let d := a * (e / 2)
  have hd : 0 < d := by unfold d; positivity
  have hdec := weighted_square_decay ctx M L hLg ε hε hε' B C hB hC d hd
  filter_upwards [hdec] with N hN
  intro f U hm μ hμ Q P hqp hq hb
  let σ' := restrictSpatialKernel f.σ U hm
  let ν := pushPAKernel σ'
  let Λ := jointOutputMeasure f.ξ ν
  let I := Finset.Icc N (ctx.C_cov * N)
  let w : ℕ → ℝ := fun l ↦ dy l ^ (ctx.σ_rat : ℝ)
  let T := ctx.hTr.cubeTrace μ f.ξ ν
  let b : ℕ → ℝ := fun l ↦
    C * ((M : ℝ) * ((M : ℝ) + M) * (B * dy N ^ (-3 * ε)) *
      dy l ^ (ctx.s - (m : ℝ) - ε) +
      ((M : ℝ) + M) ^ 2 * ((M : ℝ) + M) * ((M : ℝ) + M) *
        dy N ^ (2 * (L : ℝ) *
          ((ctx.s + (ctx.s + (m : ℝ) - ctx.d_plus) - ctx.θ) / 2 - (m : ℝ))))
  have hw (l : ℕ) : 0 < w l := Real.rpow_pos_of_pos (dy_pos l) _
  have hT (l : ℕ) (q : Cell k m) : Measurable (T l q) :=
    ctx.hTr.cubeTrace_measurable _ _ _ _ _
  have hb0 (l : ℕ) (_ : l ∈ I) : 0 ≤ b l := by
    have h1 := dy_pos N
    have h2 := dy_pos l
    unfold b
    positivity
  have hsq' (l : ℕ) (hl : l ∈ I) :
      ∫⁻ p, (∑' q, ENNReal.ofReal ((T l q p) ^ 2)) ∂Λ ≤ ENNReal.ofReal (b l) :=
    hsq N l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
      f U hm μ hμ Q P hqp hq hb
  have hsum : ∑ l ∈ I, (w l)⁻¹ * b l ≤ d := by
    have he (l : ℕ) : (w l)⁻¹ = dy l ^ (-(ctx.σ_rat : ℝ)) :=
      (Real.rpow_neg (dy_pos l).le _).symm
    simp_rw [he]
    exact hN
  obtain ⟨F, hFi, hFm, hF⟩ :=
    square_majorant Λ I w hw T hT b hb0 hsq' hd hsum
  have hmass : Λ univ ≤ ENNReal.ofReal (M : ℝ) := by
    unfold Λ ν σ'
    rw [jointOutputMeasure_eq_map_jointSpatialMeasure, Measure.map_apply
      (show Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2))
        from measurable_spatialToOutput) MeasurableSet.univ,
      preimage_univ, jointSpatialMeasure_restrictSpatialKernel,
      Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans f.hΓ_mass
  letI : IsFiniteMeasure Λ := ⟨lt_of_le_of_lt hmass ENNReal.ofReal_lt_top⟩
  have hmr : (Λ univ).toReal ≤ (M : ℝ) := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  let H : Mat k m × E m → ℝ := fun p ↦ a * c + (1 / a) * F p
  have hconst : Integrable (fun _ : Mat k m × E m ↦ a * c) Λ := integrable_const _
  have hmul : Integrable (fun p ↦ (1 / a) * F p) Λ := hFi.const_mul _
  refine ⟨H, hconst.add hmul, ?_, ?_⟩
  · change (∫ p, a * c + (1 / a) * F p ∂Λ) ≤ e
    rw [integral_add hconst hmul, integral_const, smul_eq_mul, integral_const_mul]
    change (Λ univ).toReal * (a * c) + 1 / a * (∫ p, F p ∂Λ) ≤ e
    have he1 : ((M : ℝ) + 1) * (a * c) = e / 2 := by
      unfold a
      field_simp
      <;> ring
    have he2 : 1 / a * d = e / 2 := by
      unfold d
      field_simp
    calc
      _ ≤ ((M : ℝ) + 1) * (a * c) + 1 / a * d :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left hFm (by positivity))
      _ = e := by rw [he1, he2]; ring
  · change ∀ᵐ p ∂Λ, ∀ C' : Finset (ℕ × Cell k m),
      IsAdmissibleCubeColl ctx.K'' (ctx.σ_rat : ℝ) ctx.C_cov N C' →
        ∑ c' ∈ C', T c'.1 c'.2 p ≤ H p
    filter_upwards [hF] with p hp
    intro C' hC'
    have hlevels : ∀ c' ∈ C', c'.1 ∈ I := fun c' hc' ↦
      Finset.mem_Icc.mpr ⟨(hC'.1 c' hc').1, (hC'.1 c' hc').2.1⟩
    have hcost : ∑ c' ∈ C', w c'.1 ≤ c := hC'.2.2
    calc
      _ ≤ ∑ c' ∈ C', (a * w c'.1 +
          1 / a * ((w c'.1)⁻¹ * (T c'.1 c'.2 p) ^ 2)) :=
        Finset.sum_le_sum fun c' _ ↦ weighted_young ha (hw c'.1) _
      _ = a * (∑ c' ∈ C', w c'.1) +
          1 / a * (∑ c' ∈ C', (w c'.1)⁻¹ * (T c'.1 c'.2 p) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ H p := add_le_add (mul_le_mul_of_nonneg_left hcost ha.le)
        (mul_le_mul_of_nonneg_left (hp C' hlevels) (by positivity))

private lemma path_disjoint_bound {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {μ : Measure (Z k m)} (hμ : SourceOK ctx M μ) :
    ∀ᵐ p ∂(jointOutputMeasure f.ξ (pushPAKernel f.σ)),
      ∀ C : Finset (ℕ × Cell k m),
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
          Disjoint (spatialCube c₁.1 c₁.2) (spatialCube c₂.1 c₂.2)) →
        ∑ c ∈ C, ctx.hTr.cubeTrace μ f.ξ (pushPAKernel f.σ) c.1 c.2 p ≤
          ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) p := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  have hν : ∀ᵐ A ∂f.ξ, pushPAKernel f.σ A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
      AllScaleBallBound (pushPAKernel f.σ A) (ctx.s + (m : ℝ) - ctx.d_plus) (M : ℝ) := by
    filter_upwards [family_output f hKo] with A hA
    exact ⟨hA.1, hA.2.2⟩
  have hp := ctx.hTr.path_measure_on_fiber ctx.B_chart R_s R_o
    ctx.hB_chart hRs hRo ctx.θ ctx.s (ctx.s + (m : ℝ) - ctx.d_plus)
    ctx.hθ0 ctx.hθk (alpha_pos ctx) ctx.K'' (compact_K'' ctx) hKs
    μ f.ξ (pushPAKernel f.σ) M M M hμ.1 hμ.2.2 f.hξ_supp f.hξ_ball hν
  filter_upwards [hp] with p hp'
  obtain ⟨π, _, _, hπ⟩ := hp'.2.2
  intro C hd
  exact ((hπ C ∅ (empty_subset _) (by simp)).2 hd).1

private lemma residual_domination {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {μ μ' : Measure (Z k m)} (hμ : SourceOK ctx M μ) (hle : μ' ≤ μ) :
    ∀ᵐ p ∂(jointOutputMeasure f.ξ (pushPAKernel f.σ)),
      ∀ C : Finset (ℕ × Cell k m),
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
          Disjoint (spatialCube c₁.1 c₁.2) (spatialCube c₂.1 c₂.2)) →
        ctx.hTr.trace μ' f.ξ (pushPAKernel f.σ) p -
          ∑ c ∈ C, ctx.hTr.cubeTrace μ' f.ξ (pushPAKernel f.σ) c.1 c.2 p ≤
        ctx.hTr.trace μ f.ξ (pushPAKernel f.σ) p -
          ∑ c ∈ C, ctx.hTr.cubeTrace μ f.ξ (pushPAKernel f.σ) c.1 c.2 p := by
  obtain ⟨R_s, R_o, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  letI : IsFiniteMeasure μ := source_finite hμ
  letI : IsFiniteMeasure μ' := source_finite (source_mono hle hμ)
  let ν := pushPAKernel f.σ
  let ρ := μ - μ'
  have he : ρ + μ' = μ := Measure.sub_add_cancel_of_le hle
  have hρle : ρ ≤ μ := by
    calc
      ρ ≤ ρ + μ' := le_add_of_nonneg_right bot_le
      _ = μ := he
  have hρ := source_mono hρle hμ
  have hμ' := source_mono hle hμ
  have hdom (τ : Measure (Z k m)) (hτ : SourceOK ctx M τ) :
      InTraceDomain τ f.ξ ν :=
    trace_domain f hRs hRo hKs hKo hτ ν (fun _ ↦ le_rfl)
  let w : Bool → Measure (Z k m) := fun b ↦ if b then ρ else μ'
  have hw : ∀ b ∈ (Finset.univ : Finset Bool), InTraceDomain (w b) f.ξ ν := by
    intro b _
    cases b
    · exact hdom μ' hμ'
    · exact hdom ρ hρ
  have hsum : ENNReal.ofReal (1 : ℝ) • ∑ b : Bool, w b = μ := by
    simp [Fintype.sum_bool, w, he, add_comm]
  have hsumdom : InTraceDomain (ENNReal.ofReal (1 : ℝ) • ∑ b : Bool, w b) f.ξ ν := by
    rw [hsum]
    exact hdom μ hμ
  have hadd := ctx.hTr.trace_sum_smul Finset.univ 1 (by norm_num) w f.ξ ν hw hsumdom
  rw [hsum] at hadd
  filter_upwards [hadd, path_disjoint_bound f hρ] with p hp hpath
  intro C hd
  have ht : ctx.hTr.trace μ f.ξ ν p =
      ctx.hTr.trace ρ f.ξ ν p + ctx.hTr.trace μ' f.ξ ν p := by
    simpa [Fintype.sum_bool, w, add_comm] using hp.1
  have hc (l : ℕ) (q : Cell k m) : ctx.hTr.cubeTrace μ f.ξ ν l q p =
      ctx.hTr.cubeTrace ρ f.ξ ν l q p + ctx.hTr.cubeTrace μ' f.ξ ν l q p := by
    simpa [Fintype.sum_bool, w, add_comm] using hp.2 l q
  change ctx.hTr.trace μ' f.ξ ν p -
      ∑ c ∈ C, ctx.hTr.cubeTrace μ' f.ξ ν c.1 c.2 p ≤
    ctx.hTr.trace μ f.ξ ν p - ∑ c ∈ C, ctx.hTr.cubeTrace μ f.ξ ν c.1 c.2 p
  rw [ht]
  simp_rw [hc]
  rw [Finset.sum_add_distrib]
  have hh : ∑ c ∈ C, ctx.hTr.cubeTrace ρ f.ξ ν c.1 c.2 p ≤
      ctx.hTr.trace ρ f.ξ ν p := hpath C hd
  linarith

private lemma trace_series_of_domain (ctx : Sec4ChartCtx m k)
    (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    (hdom : InTraceDomain μ ξ ν) :
    ∀ᵐ p ∂(jointOutputMeasure ξ ν),
      HasSum (fun j ↦ dyadicBand ctx.part j μ (fun _ ↦ 1) p)
        (ctx.hTr.trace μ ξ ν p) ∧
      ∀ j q, HasSum (fun j' ↦ dyadicBand ctx.part j'
        (μ.restrict (spatialCube j q)) (fun _ ↦ 1) p)
        (ctx.hTr.cubeTrace μ ξ ν j q p) := by
  obtain ⟨B, Rs, Ro, θ, D, Bout, Mμ, Cμ, Mξ, Cξ, Mν, Cν,
    hB, hRs, hRo, hθ, hθk, hα, hMμ, hCμ, hMξ, hCξ, hMν, hCν,
    hμs, hμm, hμb, hξs, hξm, hξb, hν⟩ := hdom
  obtain ⟨_, _, ht⟩ := ctx.hTr.trace_l2_and_weighted B Rs Ro
    hB hRs hRo θ D Bout hθ hθk hα
  exact (ht μ ξ ν Mμ Cμ Mξ Cξ Mν Cν hMμ hCμ hMξ hCξ hMν hCν
    hμs hμm hμb hξs hξm hξb hν).2.2

private lemma inherited_integral {ctx : Sec4ChartCtx m k} (f : Fam ctx M)
    {μ μ' : Measure (Z k m)} (hμ : SourceOK ctx M μ) (hle : μ' ≤ μ)
    (U : Set (Mat k m × Z k m)) (hm : MeasurableSet U)
    {N : ℕ} {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (hcap : U ⊆ spatialToOutput ⁻¹' captured f μ r N)
    (henv : Envelope ctx N μ' f.ξ (pushPAKernel (restrictSpatialKernel f.σ U hm)) e) :
    let σ' := restrictSpatialKernel f.σ U hm
    let ν := pushPAKernel σ'
    (∫ p, ctx.hTr.trace μ' f.ξ ν p ∂(jointOutputMeasure f.ξ ν)) ≤
      r ^ ctx.β * (jointSpatialMeasure f.ξ σ' univ).toReal + e := by
  classical
  let σ' := restrictSpatialKernel f.σ U hm
  let ν := pushPAKernel σ'
  let ν₀ := pushPAKernel f.σ
  let Γ := jointSpatialMeasure f.ξ f.σ
  let Γ' := jointSpatialMeasure f.ξ σ'
  let Λ := jointOutputMeasure f.ξ ν
  let Λ₀ := jointOutputMeasure f.ξ ν₀
  have hΓ : Γ' = Γ.restrict U :=
    jointSpatialMeasure_restrictSpatialKernel f.ξ f.σ U hm
  have hmap : Λ = Γ'.map spatialToOutput :=
    jointOutputMeasure_eq_map_jointSpatialMeasure f.ξ σ'
  have hmap₀ : Λ₀ = Γ.map spatialToOutput :=
    jointOutputMeasure_eq_map_jointSpatialMeasure f.ξ f.σ
  have hΛ : Λ ≤ Λ₀ := by
    rw [hmap, hmap₀, hΓ]
    exact Measure.map_mono Measure.restrict_le_self measurable_spatialToOutput
  have hmass : Λ univ = Γ' univ := by
    rw [hmap, Measure.map_apply measurable_spatialToOutput MeasurableSet.univ,
      preimage_univ]
  letI : IsFiniteMeasure Λ := by
    refine ⟨?_⟩
    rw [hmass, hΓ, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt ((measure_mono (subset_univ _)).trans f.hΓ_mass)
      ENNReal.ofReal_lt_top
  have hcapt : ∀ᵐ p ∂Λ, p ∈ captured f μ r N := by
    apply ae_iff.mpr
    change Λ (captured f μ r N)ᶜ = 0
    have hc := (measurable_captured f μ r N).compl
    rw [hmap, Measure.map_apply measurable_spatialToOutput hc, hΓ,
      Measure.restrict_apply (measurable_spatialToOutput hc)]
    have heq : spatialToOutput ⁻¹' (captured f μ r N)ᶜ ∩ U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.1 (hcap hp.2)
    rw [heq, measure_empty]
  obtain ⟨Rs, Ro, hRs, hRo, hKs, hKo⟩ := chart_radii ctx
  have hμ' := source_mono hle hμ
  have hdom₀ : InTraceDomain μ' f.ξ ν₀ :=
    trace_domain f hRs hRo hKs hKo hμ' ν₀ (fun _ ↦ le_rfl)
  have hdom : InTraceDomain μ' f.ξ ν :=
    trace_domain f hRs hRo hKs hKo hμ' ν
      (pushPAKernel_restrictSpatialKernel_le f.σ U hm)
  have hs₀ := (trace_series_of_domain ctx μ' f.ξ ν₀ hdom₀).filter_mono
    (ae_mono hΛ)
  have hs := trace_series_of_domain ctx μ' f.ξ ν hdom
  have hd := (residual_domination f hμ hle).filter_mono (ae_mono hΛ)
  obtain ⟨H, hHi, hHm, hH⟩ := henv
  have hpoint : ∀ᵐ p ∂Λ, ctx.hTr.trace μ' f.ξ ν p ≤ r ^ ctx.β + H p := by
    filter_upwards [hcapt, hs₀, hs, hd, hH] with p hp hp₀ hp' hdomp hHp
    obtain ⟨C, hC, hbound⟩ := hp
    have ht : ctx.hTr.trace μ' f.ξ ν p = ctx.hTr.trace μ' f.ξ ν₀ p :=
      hp'.1.unique hp₀.1
    have hc (j : ℕ) (q : Cell k m) :
        ctx.hTr.cubeTrace μ' f.ξ ν j q p =
          ctx.hTr.cubeTrace μ' f.ξ ν₀ j q p :=
      (hp'.2 j q).unique (hp₀.2 j q)
    have hres := (hdomp C hC.2.1).trans hbound
    have hsum : ∑ c ∈ C, ctx.hTr.cubeTrace μ' f.ξ ν₀ c.1 c.2 p ≤ H p := by
      simp_rw [← hc]
      exact hHp C hC
    rw [ht]
    exact (sub_le_iff_le_add.mp hres).trans (add_le_add le_rfl hsum)
  change (∫ p, ctx.hTr.trace μ' f.ξ ν p ∂Λ) ≤ r ^ ctx.β * (Γ' univ).toReal + e
  by_cases hi : Integrable (ctx.hTr.trace μ' f.ξ ν) Λ
  · have hconst : Integrable (fun _ : Mat k m × E m ↦ r ^ ctx.β) Λ :=
      integrable_const _
    calc
      _ ≤ ∫ p, r ^ ctx.β + H p ∂Λ :=
        integral_mono_ae hi (hconst.add hHi) hpoint
      _ = r ^ ctx.β * (Γ' univ).toReal + ∫ p, H p ∂Λ := by
        rw [integral_add hconst hHi, integral_const, smul_eq_mul]
        change (Λ univ).toReal * r ^ ctx.β + _ = _
        rw [hmass, mul_comm]
      _ ≤ _ := add_le_add le_rfl hHm
  · rw [integral_undef hi]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg) he.le

private lemma record_pigeonhole {X : Type*} [MeasurableSpace X] {n J : ℕ}
    (hJ : 1 ≤ J) (Γ : Fin n → Measure X) (hfin : ∀ i, IsFiniteMeasure (Γ i))
    (G : Fin n → Set X) (R : Fin n → Fin J → Set X)
    (hcover : ∀ i, G i ⊆ ⋃ b, R i b) :
    ∃ b : Fin J,
      (∑ i : Fin n, (Γ i (G i)).toReal) / (J : ℝ) ≤
        ∑ i : Fin n, (Γ i (G i ∩ R i b)).toReal := by
  classical
  let w : Fin J → ℝ := fun b ↦ ∑ i : Fin n, (Γ i (G i ∩ R i b)).toReal
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hsub (i : Fin n) : G i ⊆ ⋃ b ∈ (Finset.univ : Finset (Fin J)), G i ∩ R i b := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover i hx)
    exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨Finset.mem_univ b, hx, hb⟩⟩
  have hi (i : Fin n) : (Γ i (G i)).toReal ≤
      ∑ b : Fin J, (Γ i (G i ∩ R i b)).toReal := by
    letI := hfin i
    have hle : Γ i (G i) ≤ ∑ b : Fin J, Γ i (G i ∩ R i b) :=
      (measure_mono (hsub i)).trans (measure_biUnion_finset_le _ _)
    have htop : (∑ b : Fin J, Γ i (G i ∩ R i b)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun b _ ↦ measure_ne_top _ _
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_sum (fun b _ ↦ measure_ne_top _ _)] at hreal
    exact hreal
  have hsum : (∑ i : Fin n, (Γ i (G i)).toReal) ≤ ∑ b : Fin J, w b := by
    unfold w
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ ↦ hi i
  have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ w hne
  refine ⟨b, (div_le_iff₀ hJr).mpr ?_⟩
  calc
    _ ≤ ∑ a : Fin J, w a := hsum
    _ ≤ ∑ _a : Fin J, w b := Finset.sum_le_sum fun a ha ↦ hb a ha
    _ = w b * (J : ℝ) := by simp [mul_comm]
    _ = _ := rfl

private lemma average_upper {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) (r e : ℝ)
    (h : ∀ i, a i ≤ r * b i + e) :
    (1 / (n : ℝ)) * ∑ i, a i ≤
      r * ((1 / (n : ℝ)) * ∑ i, b i) + e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ i, (r * b i + e) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      <;> ring

private lemma average_lower {n J : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J)
    {y z t w : ℝ} (ht : t ≤ 2 * y * z)
    (hw : (n : ℝ) * (y * z / 8) / (J : ℝ) ≤ w) :
    ((1 : ℝ) / 16 / (J : ℝ)) * t ≤ 1 / (n : ℝ) * w := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ ((1 : ℝ) / 16 / (J : ℝ)) * (2 * y * z) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 1 / (n : ℝ) * ((n : ℝ) * (y * z / 8) / (J : ℝ)) := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

/-- Main output of `Sec4CommonScale`: for any `M ≥ 1`, there exist `A_0 > 1` (with `A_0 * γ > 3`),
a uniform constant `c_w > 0`, and a threshold `j_r0` (all independent of `r`!) such that whenever
`j_r ≥ j_r0` and `UniversalFailsAt ctx M j_r`, we obtain `N_* ≥ r^{-A_0(k+m) - 5}` families,
common `r`-cell bin tops `b_Q`, and fiberwise restricted events `E_i ⊆ badProdEvent` with
average mass `w ≥ c_w r^v` and ordered trace bound `(4.4)` inherited on all further restrictions. -/
theorem sec4_common_scale_and_ordered_trace {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ (A_0 : ℕ) (_ : 1 < A_0) (_ : 3 < (A_0 : ℝ) * ctx.γ)
      (c_w : ℝ) (_ : 0 < c_w) (j_r0 : ℕ),
      ∀ j_r ≥ j_r0, ctx.UniversalFailsAt M j_r →
        let r : ℝ := (2 : ℝ) ^ (-(j_r : ℤ))
        ∃ (N_star : ℕ) (_ : 1 ≤ N_star)
          (_ : r ^ (-((A_0 * (k + m) + 5 : ℕ) : ℝ)) ≤ (N_star : ℝ))
          (nonbot : Finset ((Fin k → ℤ) × (Fin m → ℤ)))
          (b_Q : ((Fin k → ℤ) × (Fin m → ℤ)) → ℝ)
          (fam : Fin N_star → ctx.FamilyWithBound M ctx.Z_borel)
          (E : Fin N_star → Set (Mat k m × Z k m))
          (hE_meas : ∀ i, MeasurableSet (E i)),
          (∀ q ∈ nonbot, 0 < b_Q q) ∧
          (∑ q ∈ nonbot, b_Q q ≤ 2 * (M : ℝ)) ∧
          (∀ i (q : (Fin k → ℤ) × (Fin m → ℤ)),
            if q ∈ nonbot then
              b_Q q / 2 ≤ ((fam i).ξ.bind (fam i).σ (spatialCube j_r q)).toReal ∧
              ((fam i).ξ.bind (fam i).σ (spatialCube j_r q)).toReal ≤ b_Q q
            else
              ((fam i).ξ.bind (fam i).σ (spatialCube j_r q)).toReal ≤ r ^ ((k + m + 2 : ℕ) : ℝ)) ∧
          (∀ i, E i ⊆ ctx.badProdEvent M (fam i) j_r) ∧
          (let σ' : Fin N_star → ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
             fun i ↦ restrictSpatialKernel (fam i).σ (E i) (hE_meas i)
           let w_tot : ℝ :=
             (1 / (N_star : ℝ)) * ∑ i : Fin N_star,
               (jointSpatialMeasure (fam i).ξ (σ' i) univ).toReal
           c_w * r ^ ctx.v ≤ w_tot) ∧
          -- Inherited ordered trace bound `(4.4)` on ANY further fiberwise restrictions `E' i ⊆ E i`
          (∀ (E' : Fin N_star → Set (Mat k m × Z k m)) (hE'_meas : ∀ i, MeasurableSet (E' i)),
            (∀ i, E' i ⊆ E i) →
            let σ'' : Fin N_star → ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
              fun i ↦ restrictSpatialKernel (fam i).σ (E' i) (hE'_meas i)
            let w' : ℝ :=
              (1 / (N_star : ℝ)) * ∑ i : Fin N_star,
                (jointSpatialMeasure (fam i).ξ (σ'' i) univ).toReal
            let μ_lt : Fin N_star → Measure (Z k m) :=
              fun i ↦ ENNReal.ofReal (1 / (N_star : ℝ)) •
                ∑ j ∈ Finset.univ.filter (fun j : Fin N_star ↦ j.val < i.val),
                  (fam j).ξ.bind (σ'' j)
            (1 / (N_star : ℝ)) * ∑ i : Fin N_star,
              ∫ p, ctx.hTr.trace (μ_lt i) (fam i).ξ (pushPAKernel (σ'' i)) p
                ∂(jointOutputMeasure (fam i).ξ (pushPAKernel (σ'' i)))
              ≤ r ^ ctx.β * w' + r ^ (ctx.β + ctx.v + 1)) := by
  classical
  obtain ⟨A, hA, hAg⟩ := choose_A ctx
  obtain ⟨L, ε, hL, hLg, hε, hε'⟩ := choose_mesh_parameters ctx
  obtain ⟨J, hJ, B, hB, hmesh⟩ := mesh_records ctx M L hL ε hε hε'
  obtain ⟨C, hC, hl2⟩ := uniform_trace_l2 ctx M
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have htend : Tendsto (fun j ↦ C * dy j ^ ctx.η) atTop (𝓝 0) := by
    simpa using (dy_rpow_tendsto ctx.hη0).const_mul C
  have hlate : ∀ᶠ j in atTop, C * dy j ^ ctx.η ≤ 1 / 2 :=
    htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((tolerance_exists ctx).and hlate)
  refine ⟨A, hA, hAg, (1 : ℝ) / 16 / (J : ℝ), by positivity, j₀, ?_⟩
  intro j hj hf
  obtain ⟨⟨d, hd, hδ, hweight⟩, hsmall⟩ := hj₀ j hj
  let r := dy j
  have hr : 0 < r := dy_pos j
  let y := r ^ ctx.η
  let z := dy d ^ ctx.a
  have hy : 0 < y := Real.rpow_pos_of_pos hr _
  have hz : 0 < z := Real.rpow_pos_of_pos (dy_pos d) _
  let n := ⌈r ^ (-((A * (k + m) + 5 : ℕ) : ℝ))⌉₊ + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hnlarge : r ^ (-((A * (k + m) + 5 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have hceil := Nat.le_ceil (r ^ (-((A * (k + m) + 5 : ℕ) : ℝ)))
    exact hceil.trans (Nat.cast_le.mpr (Nat.le_succ _))
  obtain ⟨S, b, hb, hsum, hsel⟩ := common_bins hf
  obtain ⟨f, hfam⟩ := choose_families hn hd S b hsel
  let Γ : Fin n → Measure (Mat k m × Z k m) :=
    fun i ↦ jointSpatialMeasure (f i).ξ (f i).σ
  let D : Fin n → Set (Mat k m × Z k m) :=
    fun i ↦ cutEvent (f i) (fullPrefix f i) j
  let G : Fin n → ℕ → Set (Mat k m × Z k m) :=
    fun i ↦ goodEvent (f i) (fullPrefix f i) j ε
  have hfin : ∀ i, IsFiniteMeasure (Γ i) :=
    fun i ↦ ⟨lt_of_le_of_lt (f i).hΓ_mass ENNReal.ofReal_lt_top⟩
  have hD : ∀ i, MeasurableSet (D i) :=
    fun i ↦ (measurable_goodEvent (f i) (fullPrefix f i) j ε 0).1
  have hG : ∀ i N, MeasurableSet (G i N) :=
    fun i N ↦ (measurable_goodEvent (f i) (fullPrefix f i) j ε N).2
  have hmass : ∀ i, y / 2 ≤ (Γ i (D i)).toReal := by
    intro i
    have hl := hl2 (f i) (fullPrefix f i) (fullPrefix_ok hn f i)
    have hcut := markov_cut (Γ i) (traceValue (f i) (fullPrefix f i))
      (traceValue_measurable _ _) hy hC hsmall hl
    exact cut_mass (f i) (fullPrefix f i) (hfam i).1 hcut
  have hfreq : ∀ i, ∀ᵐ p ∂Γ i, p ∈ D i →
      ∃ T : Set ℕ, ENNReal.ofReal z ≤ Filter.liminf (fun l ↦ ctx.seq.lam l T) atTop ∧
        ∀ᶠ N in atTop, N ∈ T → p ∈ G i N :=
    fun i ↦ good_frequency (f i) (fullPrefix f i) hε hδ
      (fullPrefix_ok hn f i) (hfam i).2.2
  let e := r ^ (ctx.β + ctx.v + 1)
  have he : 0 < e := Real.rpow_pos_of_pos hr _
  have henv := small_envelope ctx M L hL hLg ε hε hε' B hB e he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hmesh.and henv)
  obtain ⟨N, hN, hgood⟩ :=
    common_late_scale hn ctx.seq Γ hfin D G hD hG hy hz hmass hfreq N₀
  obtain ⟨⟨R, Q, P, hRm, hcover, hQP, hprofile⟩, hH⟩ := hN₀ N hN
  have hcov : ∀ i, G i N ⊆ ⋃ a, R (f i) a := by
    intro i p hp
    exact hcover (f i) hp.1.2
  obtain ⟨a, ha⟩ := record_pigeonhole hJ Γ hfin (fun i ↦ G i N)
    (fun i ↦ R (f i)) hcov
  let E' : Fin n → Set (Mat k m × Z k m) := fun i ↦ G i N ∩ R (f i) a
  have hEm : ∀ i, MeasurableSet (E' i) :=
    fun i ↦ (hG i N).inter (hRm (f i) a)
  refine ⟨n, hn, hnlarge, S, b, f, E', hEm, hb, hsum, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (hfam i).2.1
  · intro i p hp
    exact hp.1.1.1.1
  · have hrec : (n : ℝ) * (y * z / 8) / (J : ℝ) ≤
        ∑ i : Fin n, (Γ i (E' i)).toReal :=
      (div_le_div_of_nonneg_right hgood hJr.le).trans ha
    have hw := average_lower hn hJ hweight hrec
    dsimp only
    simp_rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply_univ]
    exact hw
  · intro U hm hsub
    let σ' : Fin n → ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
      fun i ↦ restrictSpatialKernel (f i).σ (U i) (hm i)
    have hball : ∀ i, BallProfile (f i) (U i) (hm i) N L (Q a) (P a) :=
      fun i ↦ hprofile (f i) a (U i) (hm i) ((hsub i).trans inter_subset_right)
    have hordered : ∀ i : Fin n,
        (∫ p, ctx.hTr.trace (restrictionPrefix f U hm i) (f i).ξ (pushPAKernel (σ' i)) p
          ∂(jointOutputMeasure (f i).ξ (pushPAKernel (σ' i)))) ≤
            r ^ ctx.β * (jointSpatialMeasure (f i).ξ (σ' i) univ).toReal + e := by
      intro i
      have hle := restrictionPrefix_le f U hm i
      have hμ := fullPrefix_ok hn f i
      have hμ' := source_mono hle hμ
      have hi := hH (f i) (U i) (hm i) (restrictionPrefix f U hm i) hμ'
        (Q a) (P a) (hQP a)
        (fun t ht ht' x ↦ restrictionPrefix_ball hn f U hm hball i ht ht' x)
        (hball i)
      have hcap : U i ⊆ spatialToOutput ⁻¹' captured (f i) (fullPrefix f i) r N :=
        fun p hp ↦ (hsub i hp).1.2
      exact inherited_integral (f i) hμ hle (U i) (hm i) hr he hcap hi
    exact average_upper hn
      (fun i ↦ ∫ p, ctx.hTr.trace (restrictionPrefix f U hm i) (f i).ξ
        (pushPAKernel (σ' i)) p ∂(jointOutputMeasure (f i).ξ (pushPAKernel (σ' i))))
      (fun i ↦ (jointSpatialMeasure (f i).ξ (σ' i) univ).toReal)
      (r ^ ctx.β) e hordered

end Sec4ChartCtx
end SparseCovers
