-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Defs
public import SparseCovers.Grassmannian
public import SparseCovers.Witnesses
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Shared helper lemmas

Contains shared infrastructure used across Sections 2, 3, and 4:
- Subpower (`IsSubpower`, `IsInvSubpower`) algebra along `ℓ → 0⁺`.
- `jointOutputMeasure` and `jointSpatialMeasure` integration, restriction, and pushforward lemmas.
- Dyadic cube (`spatialCube`, `outputCube`, `horizCube`) measurability, geometry, children,
  counting, and witness-in-occupied-cell ball bounds.
- Construction of even smooth compactly supported probability densities positive on a ball, and
  the positive cell comparison inequality (*Affine sections of small Hausdorff or packing dimension* `(2.3)`).
- Grassmannian and Euclidean Hausdorff/packing dimension bounds, countable violation upgrades,
  and chart compactness (`K'' = K' ∩ (Q ∘ glueMK)⁻¹ K`).
- Smoothness and derivative identities (`∂_{A_{jl}} g_{t,φ} = ∂_{u_j} g_{t, y_l φ}`) for
  `dyadicBand`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-! ### Subpower algebra -/

theorem IsSubpower.const {ℓ : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hℓ_zero : Tendsto ℓ atTop (𝓝 0)) (C : ℝ) :
    IsSubpower ℓ (fun _ ↦ C) := by
  intro ε hε
  have h1 : Tendsto (fun q ↦ (ℓ q) ^ (-ε)) atTop atTop := by
    have hinv : Tendsto (fun q ↦ (ℓ q)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hℓ_zero
          (Eventually.of_forall fun q ↦ (hℓ_pos q).1))
    have hpow : Tendsto (fun x : ℝ ↦ x ^ ε) atTop atTop := tendsto_rpow_atTop hε
    refine (hpow.comp hinv).congr fun q ↦ ?_
    rw [Function.comp_apply, Real.inv_rpow (hℓ_pos q).1.le, Real.rpow_neg (hℓ_pos q).1.le]
  exact (h1.eventually_ge_atTop C)

theorem IsSubpower.mono {ℓ f g : ℕ → ℝ} (hf : IsSubpower ℓ f)
    (hfg : ∀ᶠ q in atTop, g q ≤ f q) : IsSubpower ℓ g := by
  intro ε hε
  filter_upwards [hf ε hε, hfg] with q hq1 hq2 using hq2.trans hq1

theorem IsSubpower.add {ℓ f g : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hℓ_zero : Tendsto ℓ atTop (𝓝 0)) (hf : IsSubpower ℓ f) (hg : IsSubpower ℓ g) :
    IsSubpower ℓ (fun q ↦ f q + g q) := by
  intro ε hε
  have h2 : ∀ᶠ q in atTop, (2 : ℝ) ≤ (ℓ q) ^ (-(ε / 2)) :=
    IsSubpower.const hℓ_pos hℓ_zero 2 (ε / 2) (half_pos hε)
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε), h2] with q hfq hgq h2q
  have hpow_pos : 0 < (ℓ q) ^ (-(ε / 2)) := Real.rpow_pos_of_pos (hℓ_pos q).1 _
  calc f q + g q ≤ (ℓ q) ^ (-(ε / 2)) + (ℓ q) ^ (-(ε / 2)) := add_le_add hfq hgq
    _ = 2 * (ℓ q) ^ (-(ε / 2)) := by ring
    _ ≤ (ℓ q) ^ (-(ε / 2)) * (ℓ q) ^ (-(ε / 2)) := by gcongr
    _ = (ℓ q) ^ (-ε) := by rw [← Real.rpow_add (hℓ_pos q).1]; ring_nf

theorem IsSubpower.mul {ℓ f g : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hf_nn : ∀ᶠ q in atTop, 0 ≤ f q) (hg_nn : ∀ᶠ q in atTop, 0 ≤ g q)
    (hf : IsSubpower ℓ f) (hg : IsSubpower ℓ g) :
    IsSubpower ℓ (fun q ↦ f q * g q) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε), hf_nn, hg_nn] with
    q hfq hgq hfn hgn
  have hp : 0 ≤ (ℓ q) ^ (-(ε / 2)) := (Real.rpow_pos_of_pos (hℓ_pos q).1 _).le
  calc f q * g q ≤ (ℓ q) ^ (-(ε / 2)) * (ℓ q) ^ (-(ε / 2)) := mul_le_mul hfq hgq hgn hp
    _ = (ℓ q) ^ (-ε) := by rw [← Real.rpow_add (hℓ_pos q).1]; ring_nf

theorem IsSubpower.rpow {ℓ f : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    {p : ℝ} (hp : 0 < p) (hf_nn : ∀ᶠ q in atTop, 0 ≤ f q) (hf : IsSubpower ℓ f) :
    IsSubpower ℓ (fun q ↦ (f q) ^ p) := by
  intro ε hε
  filter_upwards [hf (ε / p) (div_pos hε hp), hf_nn] with q hfq hfn
  calc (f q) ^ p ≤ ((ℓ q) ^ (-(ε / p))) ^ p := Real.rpow_le_rpow hfn hfq hp.le
    _ = (ℓ q) ^ (-ε) := by
      rw [← Real.rpow_mul (hℓ_pos q).1.le]
      congr 1; field_simp

theorem IsSubpower.max {ℓ f g : ℕ → ℝ} (hf : IsSubpower ℓ f) (hg : IsSubpower ℓ g) :
    IsSubpower ℓ (fun q ↦ max (f q) (g q)) := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with q hfq hgq using max_le hfq hgq

theorem IsSubpower.inv_of_invSubpower {ℓ f : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hf : IsInvSubpower ℓ f) : IsSubpower ℓ (fun q ↦ (f q)⁻¹) := by
  intro ε hε
  filter_upwards [hf ε hε] with q hfq
  have hpos : 0 < (ℓ q) ^ ε := Real.rpow_pos_of_pos (hℓ_pos q).1 ε
  rw [Real.rpow_neg (hℓ_pos q).1.le]
  exact inv_anti₀ hpos hfq

theorem IsInvSubpower.of_le {ℓ f g : ℕ → ℝ} (hf : IsInvSubpower ℓ f)
    (hfg : ∀ᶠ q in atTop, f q ≤ g q) : IsInvSubpower ℓ g := by
  intro ε hε
  filter_upwards [hf ε hε, hfg] with q hfq hle using hfq.trans hle

theorem IsInvSubpower.const_mul {ℓ f : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hℓ_zero : Tendsto ℓ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (hf : IsInvSubpower ℓ f) :
    IsInvSubpower ℓ (fun q ↦ c * f q) := by
  intro ε hε
  have h1 : ∀ᶠ q in atTop, c⁻¹ ≤ (ℓ q) ^ (-(ε / 2)) :=
    IsSubpower.const hℓ_pos hℓ_zero c⁻¹ (ε / 2) (half_pos hε)
  filter_upwards [hf (ε / 2) (half_pos hε), h1] with q hfq hcq
  have hle : (ℓ q) ^ (ε / 2) ≤ c := by
    rw [Real.rpow_neg (hℓ_pos q).1.le] at hcq
    exact (inv_le_inv₀ hc (Real.rpow_pos_of_pos (hℓ_pos q).1 _)).mp hcq
  calc (ℓ q) ^ ε = (ℓ q) ^ (ε / 2) * (ℓ q) ^ (ε / 2) := by
        rw [← Real.rpow_add (hℓ_pos q).1]; ring_nf
    _ ≤ c * f q := mul_le_mul hle hfq (Real.rpow_pos_of_pos (hℓ_pos q).1 _).le hc.le

theorem IsSubpower.log_abs {ℓ : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hℓ_zero : Tendsto ℓ atTop (𝓝 0)) :
    IsSubpower ℓ (fun q ↦ 1 + |Real.log (ℓ q)|) := by
  intro ε hε
  have h1 : ∀ᶠ q in atTop, (1 + 2 / ε) ≤ (ℓ q) ^ (-(ε / 2)) :=
    IsSubpower.const hℓ_pos hℓ_zero (1 + 2 / ε) (ε / 2) (half_pos hε)
  filter_upwards [h1] with q hq
  have hℓp : 0 < ℓ q := (hℓ_pos q).1
  have hℓ1 : ℓ q ≤ 1 := (hℓ_pos q).2
  have hlog_nonpos : Real.log (ℓ q) ≤ 0 := Real.log_nonpos hℓp.le hℓ1
  have habs : |Real.log (ℓ q)| = -Real.log (ℓ q) := abs_of_nonpos hlog_nonpos
  have hle_exp : (ε / 2) * (-Real.log (ℓ q)) ≤ (ℓ q) ^ (-(ε / 2)) := by
    rw [Real.rpow_def_of_pos hℓp]
    have hx := Real.add_one_le_exp (Real.log (ℓ q) * (-(ε / 2)))
    linarith
  have hlog_le : |Real.log (ℓ q)| ≤ (2 / ε) * (ℓ q) ^ (-(ε / 2)) := by
    rw [habs]
    have h2 : 0 < ε / 2 := half_pos hε
    calc -Real.log (ℓ q) = (2 / ε) * ((ε / 2) * (-Real.log (ℓ q))) := by field_simp
      _ ≤ (2 / ε) * (ℓ q) ^ (-(ε / 2)) := by gcongr
  have hone : (1 : ℝ) ≤ (ℓ q) ^ (-(ε / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hℓp hℓ1 (by linarith)
  calc 1 + |Real.log (ℓ q)| ≤ (ℓ q) ^ (-(ε / 2)) + (2 / ε) * (ℓ q) ^ (-(ε / 2)) :=
        add_le_add hone hlog_le
    _ = (1 + 2 / ε) * (ℓ q) ^ (-(ε / 2)) := by ring
    _ ≤ (ℓ q) ^ (-(ε / 2)) * (ℓ q) ^ (-(ε / 2)) := by gcongr
    _ = (ℓ q) ^ (-ε) := by rw [← Real.rpow_add hℓp]; ring_nf

theorem not_isInvSubpower_of_subpower_mul_rpow {ℓ f g : ℕ → ℝ}
    (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hℓ_zero : Tendsto ℓ atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hf : IsInvSubpower ℓ f) (hg : IsSubpower ℓ g)
    (hle : ∀ᶠ q in atTop, f q ≤ g q * (ℓ q) ^ δ) : False := by
  have hsmall : ∀ᶠ q in atTop, (ℓ q) ^ (δ / 3) < 1 := by
    have ht : Tendsto (fun q ↦ (ℓ q) ^ (δ / 3)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (δ / 3)) (𝓝 0) (𝓝 (0 ^ (δ / 3))) :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ δ / 3)).continuousAt.tendsto
      rw [Real.zero_rpow (by positivity)] at h0
      exact h0.comp hℓ_zero
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hev : ∀ᶠ q in atTop,
      (ℓ q) ^ (δ / 3) ≤ f q ∧ g q ≤ (ℓ q) ^ (-(δ / 3)) ∧
      f q ≤ g q * (ℓ q) ^ δ ∧ (ℓ q) ^ (δ / 3) < 1 :=
    (hf (δ / 3) (by positivity)).and
      ((hg (δ / 3) (by positivity)).and (hle.and hsmall))
  obtain ⟨q, hfq, hgq, hleq, hlt1⟩ := hev.exists
  have hℓp : 0 < ℓ q := (hℓ_pos q).1
  have h1 : (ℓ q) ^ (δ / 3) ≤ (ℓ q) ^ (2 * δ / 3) := by
    calc (ℓ q) ^ (δ / 3) ≤ f q := hfq
      _ ≤ g q * (ℓ q) ^ δ := hleq
      _ ≤ (ℓ q) ^ (-(δ / 3)) * (ℓ q) ^ δ := by gcongr
      _ = (ℓ q) ^ (2 * δ / 3) := by rw [← Real.rpow_add hℓp]; ring_nf
  have h2 : (ℓ q) ^ (2 * δ / 3) < (ℓ q) ^ (δ / 3) := by
    have hsplit : (ℓ q) ^ (2 * δ / 3) = (ℓ q) ^ (δ / 3) * (ℓ q) ^ (δ / 3) := by
      rw [← Real.rpow_add hℓp]; ring_nf
    rw [hsplit]
    have hp : 0 < (ℓ q) ^ (δ / 3) := Real.rpow_pos_of_pos hℓp _
    nlinarith
  linarith

/-! ### Joint measures, restrictions, and pushforward kernels -/

theorem lintegral_jointOutputMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    [ProbabilityTheory.IsSFiniteKernel ν]
    {f : Mat k m × E m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointOutputMeasure ξ ν) = ∫⁻ A, ∫⁻ u, f (A, u) ∂(ν A) ∂ξ := by
  unfold jointOutputMeasure
  have hmeas : AEMeasurable (fun A ↦ (ν A).map (Prod.mk A)) ξ := by
    refine Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have heq : (fun A ↦ ((ν A).map (Prod.mk A)) s) =
        fun A ↦ ∫⁻ u, s.indicator 1 (A, u) ∂(ν A) := by
      funext A
      rw [Measure.map_apply measurable_prodMk_left hs,
        ← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    rw [heq]
    exact (measurable_const.indicator hs).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind hmeas hf.aemeasurable]
  congr 1; funext A
  exact lintegral_map hf measurable_prodMk_left

theorem lintegral_jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {f : Mat k m × Z k m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointSpatialMeasure ξ σ) = ∫⁻ A, ∫⁻ x, f (A, x) ∂(σ A) ∂ξ := by
  unfold jointSpatialMeasure
  have hmeas : AEMeasurable (fun A ↦ (σ A).map (Prod.mk A)) ξ := by
    refine Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have heq : (fun A ↦ ((σ A).map (Prod.mk A)) s) =
        fun A ↦ ∫⁻ x, s.indicator 1 (A, x) ∂(σ A) := by
      funext A
      rw [Measure.map_apply measurable_prodMk_left hs,
        ← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    rw [heq]
    exact (measurable_const.indicator hs).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind hmeas hf.aemeasurable]
  congr 1; funext A
  exact lintegral_map hf measurable_prodMk_left

theorem jointOutputMeasure_apply {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    [ProbabilityTheory.IsSFiniteKernel ν]
    {s : Set (Mat k m × E m)} (hs : MeasurableSet s) :
    jointOutputMeasure ξ ν s = ∫⁻ A, ν A (Prod.mk A ⁻¹' s) ∂ξ := by
  calc jointOutputMeasure ξ ν s
      = ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(jointOutputMeasure ξ ν) :=
        (lintegral_indicator_one hs).symm
    _ = ∫⁻ A, ∫⁻ u, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, u) ∂(ν A) ∂ξ :=
        lintegral_jointOutputMeasure ξ ν (measurable_const.indicator hs)
    _ = ∫⁻ A, ∫⁻ u, (Prod.mk A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂(ν A) ∂ξ := rfl
    _ = ∫⁻ A, ν A (Prod.mk A ⁻¹' s) ∂ξ := by
        congr 1; funext A; exact lintegral_indicator_one (measurable_prodMk_left hs)

theorem jointSpatialMeasure_apply {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {s : Set (Mat k m × Z k m)} (hs : MeasurableSet s) :
    jointSpatialMeasure ξ σ s = ∫⁻ A, σ A (Prod.mk A ⁻¹' s) ∂ξ := by
  calc jointSpatialMeasure ξ σ s
      = ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(jointSpatialMeasure ξ σ) :=
        (lintegral_indicator_one hs).symm
    _ = ∫⁻ A, ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, x) ∂(σ A) ∂ξ :=
        lintegral_jointSpatialMeasure ξ σ (measurable_const.indicator hs)
    _ = ∫⁻ A, ∫⁻ x, (Prod.mk A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(σ A) ∂ξ := rfl
    _ = ∫⁻ A, σ A (Prod.mk A ⁻¹' s) ∂ξ := by
        congr 1; funext A; exact lintegral_indicator_one (measurable_prodMk_left hs)

theorem jointOutputMeasure_univ_le {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    {M_ξ M_ν : ℝ} (hMξ : 0 ≤ M_ξ) (hMν : 0 ≤ M_ν)
    (hξ : ξ univ ≤ ENNReal.ofReal M_ξ)
    (hν : ∀ᵐ A ∂ξ, ν A univ ≤ ENNReal.ofReal M_ν) :
    jointOutputMeasure ξ ν univ ≤ ENNReal.ofReal (M_ξ * M_ν) := by
  let E_good : Set (Mat k m) := {A | ν A univ ≤ ENNReal.ofReal M_ν}
  have hE : MeasurableSet E_good :=
    (ν.measurable_coe MeasurableSet.univ) measurableSet_Iic
  classical
  let ν' : ProbabilityTheory.Kernel (Mat k m) (E m) :=
    ⟨fun A ↦ if A ∈ E_good then ν A else 0, by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have heq : (fun A ↦ (if A ∈ E_good then ν A else 0) s) =
          E_good.piecewise (fun A ↦ ν A s) (fun _ ↦ 0) := by
        funext A; by_cases hA : A ∈ E_good <;> simp [Set.piecewise, hA]
      rw [heq]
      exact Measurable.piecewise hE (ν.measurable_coe hs) measurable_const⟩
  haveI : ProbabilityTheory.IsFiniteKernel ν' := by
    refine ⟨⟨ENNReal.ofReal M_ν, ENNReal.ofReal_lt_top, fun A ↦ ?_⟩⟩
    change (if A ∈ E_good then ν A else 0) univ ≤ ENNReal.ofReal M_ν
    by_cases hA : A ∈ E_good
    · rw [if_pos hA]; exact hA
    · rw [if_neg hA]; simp
  have hae_eq : (fun A ↦ (ν A).map (Prod.mk A)) =ᵐ[ξ] (fun A ↦ (ν' A).map (Prod.mk A)) := by
    filter_upwards [hν] with A hA
    have hA' : A ∈ E_good := hA
    change (ν A).map (Prod.mk A) = (if A ∈ E_good then ν A else 0).map (Prod.mk A)
    simp [hA']
  have hbind_eq : jointOutputMeasure ξ ν = jointOutputMeasure ξ ν' :=
    Measure.bind_congr_right hae_eq
  rw [hbind_eq, jointOutputMeasure_apply ξ ν' MeasurableSet.univ]
  calc ∫⁻ A, ν' A (Prod.mk A ⁻¹' univ) ∂ξ
      = ∫⁻ A, ν' A univ ∂ξ := by rfl
    _ ≤ ∫⁻ _A, ENNReal.ofReal M_ν ∂ξ := by
        refine lintegral_mono fun A ↦ ?_
        change (if A ∈ E_good then ν A else 0) univ ≤ ENNReal.ofReal M_ν
        by_cases hA : A ∈ E_good
        · rw [if_pos hA]; exact hA
        · rw [if_neg hA]; simp
    _ = ENNReal.ofReal M_ν * ξ univ := lintegral_const _
    _ ≤ ENNReal.ofReal M_ν * ENNReal.ofReal M_ξ := by gcongr
    _ = ENNReal.ofReal (M_ξ * M_ν) := by
        rw [mul_comm, ← ENNReal.ofReal_mul hMξ]

instance instIsSFiniteKernel_pushPAKernel {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    ProbabilityTheory.IsSFiniteKernel (pushPAKernel σ) := by
  refine ⟨⟨fun n ↦ pushPAKernel (ProbabilityTheory.Kernel.seq σ n),
    fun n ↦ ⟨by
      obtain ⟨C, hC_lt, hC⟩ :=
        (ProbabilityTheory.Kernel.isFiniteKernel_seq σ n).exists_univ_le
      refine ⟨C, hC_lt, fun A ↦ ?_⟩
      change ((ProbabilityTheory.Kernel.seq σ n A).map (PA A)) univ ≤ C
      have hPA : Measurable (PA A) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      rw [Measure.map_apply hPA MeasurableSet.univ, preimage_univ]
      exact hC A⟩, ?_⟩⟩
  ext A s hs
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [ProbabilityTheory.Kernel.sum_apply' _ A hs]
  change ((σ A).map (PA A)) s = ∑' n, ((ProbabilityTheory.Kernel.seq σ n A).map (PA A)) s
  rw [Measure.map_apply hPA hs]
  simp_rw [Measure.map_apply hPA hs]
  have hsum := congrArg (fun κ : ProbabilityTheory.Kernel (Mat k m) (Z k m) ↦ κ A (PA A ⁻¹' s))
    (ProbabilityTheory.Kernel.kernel_sum_seq σ).symm
  simpa only [ProbabilityTheory.Kernel.sum_apply' _ A (hPA hs)] using hsum

theorem jointOutputMeasure_eq_map_jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    jointOutputMeasure ξ (pushPAKernel σ) =
      (jointSpatialMeasure ξ σ).map (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) := by
  have hmap_meas : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [jointOutputMeasure_apply ξ (pushPAKernel σ) hs,
    Measure.map_apply hmap_meas hs,
    jointSpatialMeasure_apply ξ σ (hmap_meas hs)]
  congr 1; funext A
  have hPA_A : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change ((σ A).map (PA A)) (Prod.mk A ⁻¹' s) = _
  rw [Measure.map_apply hPA_A (measurable_prodMk_left hs)]
  rfl

/-- Restrict a spatial kernel `σ` to a measurable event `E ⊆ Mat k m × Z k m` on each fiber. -/
def restrictSpatialKernel {k m : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
  ⟨fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E), by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E) s) =
        fun A ↦ ∫⁻ x, (E ∩ (univ ×ˢ s)).indicator 1 (A, x) ∂(σ A) := by
      funext A
      rw [Measure.restrict_apply hs, ← lintegral_indicator_one
        (hs.inter (measurable_prodMk_left hE))]
      congr 1; funext x
      by_cases h1 : x ∈ s <;> by_cases h2 : (A, x) ∈ E <;> simp [Set.indicator, h1, h2]
    rw [heq]
    exact (measurable_const.indicator (hE.inter (MeasurableSet.univ.prod hs))).lintegral_kernel_prod_right'⟩

instance instIsSFiniteKernel_restrictSpatialKernel {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ProbabilityTheory.IsSFiniteKernel (restrictSpatialKernel σ E hE) := by
  refine ⟨⟨fun n ↦ restrictSpatialKernel (ProbabilityTheory.Kernel.seq σ n) E hE,
    fun n ↦ ⟨by
      obtain ⟨C, hC_lt, hC⟩ :=
        (ProbabilityTheory.Kernel.isFiniteKernel_seq σ n).exists_univ_le
      refine ⟨C, hC_lt, fun A ↦ ?_⟩
      exact (Measure.restrict_le_self univ).trans (hC A)⟩, ?_⟩⟩
  ext A s hs
  rw [ProbabilityTheory.Kernel.sum_apply' _ A hs]
  change (σ A).restrict (Prod.mk A ⁻¹' E) s =
    ∑' n, (ProbabilityTheory.Kernel.seq σ n A).restrict (Prod.mk A ⁻¹' E) s
  rw [Measure.restrict_apply hs]
  simp_rw [Measure.restrict_apply hs]
  have hsum := congrArg (fun κ : ProbabilityTheory.Kernel (Mat k m) (Z k m) ↦
    κ A (s ∩ Prod.mk A ⁻¹' E)) (ProbabilityTheory.Kernel.kernel_sum_seq σ).symm
  simpa only [ProbabilityTheory.Kernel.sum_apply' _ A (hs.inter (measurable_prodMk_left hE))] using hsum

theorem jointSpatialMeasure_restrictSpatialKernel {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    jointSpatialMeasure ξ (restrictSpatialKernel σ E hE) =
      (jointSpatialMeasure ξ σ).restrict E := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, jointSpatialMeasure_apply ξ _ hs,
    jointSpatialMeasure_apply ξ σ (hs.inter hE)]
  congr 1; funext A
  change (σ A).restrict (Prod.mk A ⁻¹' E) (Prod.mk A ⁻¹' s) = _
  rw [Measure.restrict_apply (measurable_prodMk_left hs)]
  rfl

theorem bind_restrictSpatialKernel_le {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ξ.bind (restrictSpatialKernel σ E hE) ≤ ξ.bind σ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.bind_apply hs (restrictSpatialKernel σ E hE).measurable.aemeasurable,
    Measure.bind_apply hs σ.measurable.aemeasurable]
  exact lintegral_mono fun A ↦ Measure.restrict_le_self s

theorem pushPAKernel_restrictSpatialKernel_le {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) (A : Mat k m) :
    pushPAKernel (restrictSpatialKernel σ E hE) A ≤ pushPAKernel σ A := by
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  change ((σ A).restrict (Prod.mk A ⁻¹' E)).map (PA A) s ≤ (σ A).map (PA A) s
  rw [Measure.map_apply hPA hs, Measure.map_apply hPA hs]
  exact Measure.restrict_le_self _

theorem BallBoundAt.of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ' μ : Measure X} {D C t : ℝ} (hle : μ' ≤ μ) (h : BallBoundAt μ D C t) :
    BallBoundAt μ' D C t := fun x ↦ (hle _).trans (h x)

theorem AllScaleBallBound.of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ' μ : Measure X} {D C : ℝ} (hle : μ' ≤ μ) (h : AllScaleBallBound μ D C) :
    AllScaleBallBound μ' D C := fun t ht0 ht1 ↦ (h t ht0 ht1).of_le hle

theorem AllScaleBallBound.mono_exp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D₁ D₂ C : ℝ} (hC : 0 ≤ C) (hD : D₁ ≤ D₂) (h : AllScaleBallBound μ D₂ C) :
    AllScaleBallBound μ D₁ C := by
  intro t ht0 ht1 x
  refine (h t ht0 ht1 x).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : t ^ D₂ ≤ t ^ D₁ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hD
  exact mul_le_mul_of_nonneg_left hpow hC

/-! ### Dyadic cubes, counting, and witness-in-occupied-cell ball bounds -/

theorem measurable_spatialCell {k m : ℕ} (j : ℕ) : Measurable (@spatialCell k m j) := by
  unfold spatialCell
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_pi_iff.mpr fun i ↦ ?_)
  · exact Int.measurable_floor.comp (measurable_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst))
  · exact Int.measurable_floor.comp (measurable_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd))

theorem measurable_outputCell {m : ℕ} (j : ℕ) : Measurable (@outputCell m j) := by
  unfold outputCell
  exact measurable_pi_iff.mpr fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

theorem measurable_horizCell {k : ℕ} (j : ℕ) : Measurable (@horizCell k j) := by
  unfold horizCell
  exact measurable_pi_iff.mpr fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

theorem measurableSet_spatialCube {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (spatialCube j q) :=
  (measurable_spatialCell j) (measurableSet_singleton q)

theorem measurableSet_outputCube {m : ℕ} (j : ℕ) (q : Fin m → ℤ) :
    MeasurableSet (outputCube j q) :=
  (measurable_outputCell j) (measurableSet_singleton q)

theorem measurableSet_horizCube {k : ℕ} (j : ℕ) (q : Fin k → ℤ) :
    MeasurableSet (horizCube j q) :=
  (measurable_horizCell j) (measurableSet_singleton q)

theorem spatialCube_disjoint {k m : ℕ} {j : ℕ} {q₁ q₂ : (Fin k → ℤ) × (Fin m → ℤ)}
    (h : q₁ ≠ q₂) : Disjoint (spatialCube j q₁) (spatialCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

theorem outputCube_disjoint {m : ℕ} {j : ℕ} {q₁ q₂ : Fin m → ℤ}
    (h : q₁ ≠ q₂) : Disjoint (outputCube j q₁) (outputCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

theorem horizCube_disjoint {k : ℕ} {j : ℕ} {q₁ q₂ : Fin k → ℤ}
    (h : q₁ ≠ q₂) : Disjoint (horizCube j q₁) (horizCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

private lemma abs_sub_le_inv_two_pow_of_floor_eq {j : ℕ} {a b : ℝ}
    (h : ⌊(2 : ℝ) ^ j * a⌋ = ⌊(2 : ℝ) ^ j * b⌋) :
    |a - b| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ha1 : (⌊(2 : ℝ) ^ j * a⌋ : ℝ) ≤ (2 : ℝ) ^ j * a := Int.floor_le _
  have ha2 : (2 : ℝ) ^ j * a < (⌊(2 : ℝ) ^ j * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(2 : ℝ) ^ j * a⌋ : ℝ) ≤ (2 : ℝ) ^ j * b := h ▸ Int.floor_le _
  have hb2 : (2 : ℝ) ^ j * b < (⌊(2 : ℝ) ^ j * a⌋ : ℝ) + 1 := h ▸ Int.lt_floor_add_one _
  have hdiff : |(2 : ℝ) ^ j * (a - b)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos h2j] at hdiff
  calc |a - b| = (2 : ℝ) ^ (-(j : ℤ)) * ((2 : ℝ) ^ j * |a - b|) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2j.ne', one_mul]
    _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * 1 := by gcongr
    _ = (2 : ℝ) ^ (-(j : ℤ)) := mul_one _

private lemma dist_le_sqrt_mul_of_floor_eq {d : ℕ} {j : ℕ} {u v : E d}
    (h : ∀ i : Fin d, ⌊(2 : ℝ) ^ j * u i⌋ = ⌊(2 : ℝ) ^ j * v i⌋) :
    dist u v ≤ Real.sqrt d * (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hsum : ∑ i : Fin d, ‖(u - v) i‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by
    calc ∑ i : Fin d, ‖(u - v) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have habs : |u i - v i| ≤ (2 : ℝ) ^ (-(j : ℤ)) := abs_sub_le_inv_two_pow_of_floor_eq (h i)
          simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - v i)]) habs
      _ = (d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by simp
  calc √(∑ i : Fin d, ‖(u - v) i‖ ^ 2)
      ≤ √((d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (2 : ℝ) ^ (-(j : ℤ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

theorem spatialCube_dist_le {k m : ℕ} {j : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)}
    {x y : Z k m} (hx : x ∈ spatialCube j q) (hy : y ∈ spatialCube j q) :
    dist x y ≤ Real.sqrt (max k m) * (2 : ℝ) ^ (-(j : ℤ)) := by
  have heq : spatialCell j x = spatialCell j y := hx.trans hy.symm
  have h1 : dist x.1 y.1 ≤ Real.sqrt k * (2 : ℝ) ^ (-(j : ℤ)) :=
    dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (congrArg Prod.fst heq) i
  have h2 : dist x.2 y.2 ≤ Real.sqrt m * (2 : ℝ) ^ (-(j : ℤ)) :=
    dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (congrArg Prod.snd heq) i
  rw [Prod.dist_eq]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast le_max_left k m)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right k m)) (by positivity)

theorem outputCube_dist_le {m : ℕ} {j : ℕ} {q : Fin m → ℤ}
    {u v : E m} (hu : u ∈ outputCube j q) (hv : v ∈ outputCube j q) :
    dist u v ≤ Real.sqrt m * (2 : ℝ) ^ (-(j : ℤ)) :=
  dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (hu.trans hv.symm) i

/-- Every spatial cube of side `2⁻ʲ` is the finite disjoint union of `2^{k+m}` child cubes of
side `2^{-(j+1)}`. -/
theorem spatialCube_eq_biUnion_children {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    ∃ ch : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
      spatialCube j q = ⋃ q' ∈ ch, spatialCube (j + 1) q' ∧
      ∀ q' ∈ ch, spatialCube (j + 1) q' ⊆ spatialCube j q := by
  let ch1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun i : Fin k ↦ ({2 * q.1 i, 2 * q.1 i + 1} : Finset ℤ)
  let ch2 : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ ({2 * q.2 i, 2 * q.2 i + 1} : Finset ℤ)
  refine ⟨ch1 ×ˢ ch2, ?_, ?_⟩
  · have hfloor_double : ∀ (a : ℝ) (n : ℤ),
        ⌊(2 : ℝ) ^ j * a⌋ = n ↔
          ⌊(2 : ℝ) ^ (j + 1) * a⌋ = 2 * n ∨ ⌊(2 : ℝ) ^ (j + 1) * a⌋ = 2 * n + 1 := by
      intro a n
      have hpow : (2 : ℝ) ^ (j + 1) * a = 2 * ((2 : ℝ) ^ j * a) := by ring
      rw [hpow]
      set t := (2 : ℝ) ^ j * a
      constructor
      · intro hn
        have h1 : (n : ℝ) ≤ t := hn ▸ Int.floor_le t
        have h2 : t < (n : ℝ) + 1 := hn ▸ Int.lt_floor_add_one t
        by_cases hmid : 2 * t < (2 * n + 1 : ℤ)
        · left; rw [Int.floor_eq_iff]; push_cast at hmid ⊢; constructor <;> linarith
        · right; rw [Int.floor_eq_iff]; push_cast at hmid ⊢; constructor <;> linarith
      · rintro (h | h)
        · rw [Int.floor_eq_iff] at h ⊢; push_cast at h; constructor <;> linarith
        · rw [Int.floor_eq_iff] at h ⊢; push_cast at h; constructor <;> linarith
    ext x
    simp only [spatialCube, spatialCell, mem_setOf_eq, mem_iUnion₂, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, funext_iff,
      ch1, ch2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨spatialCell (j + 1) x, ⟨fun i ↦ (hfloor_double (x.1 i) (q.1 i)).mp (h1 i),
        fun i ↦ (hfloor_double (x.2 i) (q.2 i)).mp (h2 i)⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · rintro ⟨q', ⟨hq1, hq2⟩, hx1, hx2⟩
      refine ⟨fun i ↦ (hfloor_double (x.1 i) (q.1 i)).mpr ?_,
        fun i ↦ (hfloor_double (x.2 i) (q.2 i)).mpr ?_⟩
      · have h := hq1 i; rw [← hx1 i] at h; exact h
      · have h := hq2 i; rw [← hx2 i] at h; exact h
  · intro q' hq' x hx
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
      ch1, ch2] at hq'
    simp only [spatialCube, spatialCell, mem_setOf_eq, Prod.ext_iff, funext_iff] at hx ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := hq'.1 i; rw [← hx.1 i] at h
      have hpow : (2 : ℝ) ^ (j + 1) * x.1 i = 2 * ((2 : ℝ) ^ j * x.1 i) := by ring
      rw [hpow] at h
      rcases h with h | h <;> rw [Int.floor_eq_iff] at h ⊢ <;> push_cast at h <;> constructor <;> linarith
    · have h := hq'.2 i; rw [← hx.2 i] at h
      have hpow : (2 : ℝ) ^ (j + 1) * x.2 i = 2 * ((2 : ℝ) ^ j * x.2 i) := by ring
      rw [hpow] at h
      rcases h with h | h <;> rw [Int.floor_eq_iff] at h ⊢ <;> push_cast at h <;> constructor <;> linarith

private lemma floor_cell_closedBall_card_le {d : ℕ} {R : ℝ} (hR : 0 < R) (j : ℕ) :
    let f : E d → (Fin d → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
    (f '' Metric.closedBall (0 : E d) R).Finite ∧
      ((f '' Metric.closedBall (0 : E d) R).ncard : ℝ) ≤
        (4 * R + 6) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
  intro f
  let M : ℤ := ⌈(2 : ℝ) ^ j * R⌉ + 1
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-M) M
  have hsub : f '' Metric.closedBall (0 : E d) R ⊆ (S : Set (Fin d → ℤ)) := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, S]
    intro i
    have hui : |u i| ≤ R := by
      have h1 : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      simpa [Real.norm_eq_abs] using h1.trans hu
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul : |(2 : ℝ) ^ j * u i| ≤ (2 : ℝ) ^ j * R := by
      rw [abs_mul, abs_of_pos h2j]; exact mul_le_mul_of_nonneg_left hui h2j.le
    rw [abs_le] at hmul
    have hceil : (2 : ℝ) ^ j * R ≤ (⌈(2 : ℝ) ^ j * R⌉ : ℝ) := Int.le_ceil _
    constructor
    · exact Int.le_floor.mpr (by push_cast [M]; linarith)
    · exact Int.floor_le_iff.mpr (by push_cast [M]; linarith)
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  have hcard_le : (f '' Metric.closedBall (0 : E d) R).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hsub S.finite_toSet
  have hM_nn : (0 : ℤ) ≤ M := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ j * R := by positivity
    have h1 : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ j * R⌉ := Int.ceil_nonneg this
    omega
  have hIcc_card : ((Finset.Icc (-M) M).card : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ M + 1 - -M := by omega
    have heq : (M + 1 - -M).toNat = (2 * M + 1).toNat := by congr 1; omega
    rw [heq]
    have h2nn : (0 : ℤ) ≤ 2 * M + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg h2nn
  have hScard : (S.card : ℝ) = ((2 * M + 1 : ℤ) : ℝ) ^ d := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, hIcc_card]
  have hM_bound : ((2 * M + 1 : ℤ) : ℝ) ≤ (4 * R + 6) * (2 : ℝ) ^ j := by
    have hlt : (⌈(2 : ℝ) ^ j * R⌉ : ℝ) < (2 : ℝ) ^ j * R + 1 := Int.ceil_lt_add_one _
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hcast : ((2 * M + 1 : ℤ) : ℝ) = 2 * ((⌈(2 : ℝ) ^ j * R⌉ : ℝ) + 1) + 1 := by
      push_cast [M]; ring
    nlinarith
  have hrpow_eq : ((2 : ℝ) ^ j) ^ d = ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by positivity), Real.rpow_natCast,
      inv_pow, inv_inv]
  calc ((f '' Metric.closedBall (0 : E d) R).ncard : ℝ)
      ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ d := hScard
    _ ≤ ((4 * R + 6) * (2 : ℝ) ^ j) ^ d := by
        refine pow_le_pow_left₀ ?_ hM_bound d
        have : (0 : ℤ) ≤ 2 * M + 1 := by omega
        exact_mod_cast this
    _ = (4 * R + 6) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
        rw [mul_pow, hrpow_eq]

/-- Number of output dyadic `2⁻ʲ`-cubes meeting `closedBall 0 R_o` is `O(2^{j m})`. -/
theorem outputCell_closedBall_card_le {m : ℕ} {R_o : ℝ} (hR : 0 < R_o) :
    ∃ C > 0, ∀ j : ℕ, (outputCell j '' Metric.closedBall (0 : E m) R_o).Finite ∧
      ((outputCell j '' Metric.closedBall (0 : E m) R_o).ncard : ℝ) ≤
        C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) :=
  ⟨(4 * R_o + 6) ^ m, by positivity, fun j ↦ floor_cell_closedBall_card_le hR j⟩

/-- Number of spatial dyadic `2⁻ʲ`-cubes meeting `closedBall 0 R_s` is `O(2^{j (k+m)})`. -/
theorem spatialCell_closedBall_card_le {k m : ℕ} {R_s : ℝ} (hR : 0 < R_s) :
    ∃ C > 0, ∀ j : ℕ, (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).Finite ∧
      ((spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard : ℝ) ≤
        C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) := by
  refine ⟨(4 * R_s + 6) ^ (k + m), by positivity, fun j ↦ ?_⟩
  have hk := floor_cell_closedBall_card_le (d := k) hR j
  have hm := floor_cell_closedBall_card_le (d := m) hR j
  let f1 : E k → (Fin k → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
  let f2 : E m → (Fin m → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
  have hsub : spatialCell j '' Metric.closedBall (0 : Z k m) R_s ⊆
      (f1 '' Metric.closedBall (0 : E k) R_s) ×ˢ (f2 '' Metric.closedBall (0 : E m) R_s) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx
    exact ⟨⟨x.1, hx.1, rfl⟩, ⟨x.2, hx.2, rfl⟩⟩
  refine ⟨(hk.1.prod hm.1).subset hsub, ?_⟩
  have hnc : (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard ≤
      (f1 '' Metric.closedBall (0 : E k) R_s).ncard *
      (f2 '' Metric.closedBall (0 : E m) R_s).ncard := by
    calc (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard
        ≤ ((f1 '' Metric.closedBall (0 : E k) R_s) ×ˢ
            (f2 '' Metric.closedBall (0 : E m) R_s)).ncard :=
          Set.ncard_le_ncard hsub (hk.1.prod hm.1)
      _ = _ := Set.ncard_prod
  calc ((spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard : ℝ)
      ≤ ((f1 '' Metric.closedBall (0 : E k) R_s).ncard : ℝ) *
          ((f2 '' Metric.closedBall (0 : E m) R_s).ncard : ℝ) := by exact_mod_cast hnc
    _ ≤ ((4 * R_s + 6) ^ k * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(k : ℝ))) *
          ((4 * R_s + 6) ^ m * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ))) :=
        mul_le_mul hk.2 hm.2 (Nat.cast_nonneg _) (by positivity)
    _ = (4 * R_s + 6) ^ (k + m) * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) := by
        rw [pow_add, Nat.cast_add, neg_add, Real.rpow_add (by positivity)]
        ring

private lemma floor_sub_abs_le_two {j : ℕ} {a b : ℝ} (h : |a - b| ≤ (2 : ℝ) ^ (-(j : ℤ))) :
    ⌊(2 : ℝ) ^ j * b⌋ - 2 ≤ ⌊(2 : ℝ) ^ j * a⌋ ∧ ⌊(2 : ℝ) ^ j * a⌋ ≤ ⌊(2 : ℝ) ^ j * b⌋ + 2 := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmul : |(2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b| ≤ 1 := by
    have : (2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b = (2 : ℝ) ^ j * (a - b) := by ring
    rw [this, abs_mul, abs_of_pos h2j]
    calc (2 : ℝ) ^ j * |a - b| ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) := by gcongr
      _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
  rw [abs_le] at hmul
  have hb1 : (⌊(2 : ℝ) ^ j * b⌋ : ℝ) ≤ (2 : ℝ) ^ j * b := Int.floor_le _
  have hb2 : (2 : ℝ) ^ j * b < (⌊(2 : ℝ) ^ j * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith)
  · exact Int.floor_le_iff.mpr (by push_cast; linarith)

/-- Witness-in-occupied-cell: if every spatial `2⁻ʲ`-cube meeting the support of `μ` has mass
at most `M`, then every ball of radius `2⁻ʲ` has `μ`-mass at most `C_{k, m} * M`. -/
theorem ballBound_of_spatialCube_bound {k m : ℕ} :
    ∃ C > 0, ∀ (j : ℕ) (μ : Measure (Z k m)) (M : ℝ), 0 ≤ M →
      (∀ q, μ (spatialCube j q) ≤ ENNReal.ofReal M) →
      ∀ x : Z k m, μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (C * M) := by
  refine ⟨(5 : ℝ) ^ (k + m), by positivity, fun j μ M hM hcube x ↦ ?_⟩
  let q0 := spatialCell j x
  let S1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun i : Fin k ↦ Finset.Icc (q0.1 i - 2) (q0.1 i + 2)
  let S2 : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ Finset.Icc (q0.2 i - 2) (q0.2 i + 2)
  have hcov : Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ))) ⊆
      ⋃ q ∈ (S1 ×ˢ S2), spatialCube j q := by
    intro y hy
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    refine mem_iUnion₂.mpr ⟨spatialCell j y, ?_, rfl⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, S1, S2]
    refine ⟨fun i ↦ floor_sub_abs_le_two ?_, fun i ↦ floor_sub_abs_le_two ?_⟩
    · have h1 : ‖(y.1 - x.1) i‖ ≤ ‖y.1 - x.1‖ := PiLp.norm_apply_le (y.1 - x.1) i
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.1
    · have h1 : ‖(y.2 - x.2) i‖ ≤ ‖y.2 - x.2‖ := PiLp.norm_apply_le (y.2 - x.2) i
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.2
  have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
    rw [Int.card_Icc]; omega
  have hcard : ((S1 ×ˢ S2).card : ℝ) = (5 : ℝ) ^ (k + m) := by
    simp only [Finset.card_product, S1, S2, Fintype.card_piFinset, hfive, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  calc μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ))))
      ≤ μ (⋃ q ∈ (S1 ×ˢ S2), spatialCube j q) := measure_mono hcov
    _ ≤ ∑ q ∈ (S1 ×ˢ S2), μ (spatialCube j q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (S1 ×ˢ S2), ENNReal.ofReal M := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = ((S1 ×ˢ S2).card : ℝ≥0∞) * ENNReal.ofReal M := by simp
    _ = ENNReal.ofReal ((5 : ℝ) ^ (k + m) * M) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]

/-- Witness-in-occupied-cell for output `2⁻ʲ`-cubes: if every output `2⁻ʲ`-cube has `ν`-mass
at most `M`, then every ball of radius `2⁻ʲ` has `ν`-mass at most `C_m * M`. -/
theorem ballBound_of_outputCube_bound {m : ℕ} :
    ∃ C > 0, ∀ (j : ℕ) (ν : Measure (E m)) (M : ℝ), 0 ≤ M →
      (∀ q, ν (outputCube j q) ≤ ENNReal.ofReal M) →
      ∀ u : E m, ν (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (C * M) := by
  refine ⟨(5 : ℝ) ^ m, by positivity, fun j ν M hM hcube u ↦ ?_⟩
  let q0 := outputCell j u
  let S : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ Finset.Icc (q0 i - 2) (q0 i + 2)
  have hcov : Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ))) ⊆
      ⋃ q ∈ S, outputCube j q := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    refine mem_iUnion₂.mpr ⟨outputCell j v, ?_, rfl⟩
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, S]
    intro i
    have h1 : ‖(v - u) i‖ ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) i
    exact floor_sub_abs_le_two (by simpa [Real.norm_eq_abs] using h1.trans hv)
  have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
    rw [Int.card_Icc]; omega
  have hcard : (S.card : ℝ) = (5 : ℝ) ^ m := by
    simp only [S, Fintype.card_piFinset, hfive, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc ν (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ))))
      ≤ ν (⋃ q ∈ S, outputCube j q) := measure_mono hcov
    _ ≤ ∑ q ∈ S, ν (outputCube j q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, ENNReal.ofReal M := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal M := by simp
    _ = ENNReal.ofReal ((5 : ℝ) ^ m * M) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]

/-! ### Even smooth bump probability density & positive cell comparison (*Affine sections of small Hausdorff or packing dimension* `(2.3)`) -/

/-- Existence of an even smooth compactly supported probability density `ψ` on `ℝᵐ` bounded
below by a positive constant `c₀ > 0` on `closedBall 0 R`. -/
theorem exists_even_smoothProbDensity_pos_on_ball (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ (ψ : E m → ℝ) (c₀ : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧
      0 < c₀ ∧ ∀ v ∈ Metric.closedBall (0 : E m) R, c₀ ≤ ψ v := by
  let f : ContDiffBump (0 : E m) := ⟨R, R + 1, hR, by linarith⟩
  let g : E m → ℝ := fun v ↦ (1 / 2 : ℝ) * (f v + f (-v))
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul (f.contDiff.add (f.contDiff.comp contDiff_neg))
  have hg_supp : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun v ↦ f (-v)) :=
      f.hasCompactSupport.comp_homeomorph (Homeomorph.neg (E m))
    exact (f.hasCompactSupport.add h1).mul_left
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by
    dsimp only [g]; linarith [f.nonneg (x := v), f.nonneg (x := -v)]
  have hg_one : ∀ v ∈ Metric.closedBall (0 : E m) R, g v = 1 := by
    intro v hv
    have hv' : -v ∈ Metric.closedBall (0 : E m) R := by simpa [Metric.mem_closedBall] using hv
    have h1 : f v = 1 := f.one_of_mem_closedBall hv
    have h2 : f (-v) = 1 := f.one_of_mem_closedBall hv'
    dsimp only [g]; linarith
  have hg_int_pos : 0 < ∫ v : E m, g v := by
    have hcont : Continuous g := hg_cont.continuous
    have hint : Integrable g := hcont.integrable_of_hasCompactSupport hg_supp
    have hg0 : 0 < g 0 := by
      have : g 0 = 1 := hg_one 0 (Metric.mem_closedBall_self hR.le)
      linarith
    exact integral_pos_of_integrable_nonneg_nonzero hcont hint hg_nn (ne_of_gt hg0)
  let c₀ : ℝ := (∫ v : E m, g v)⁻¹
  let ψ : E m → ℝ := fun v ↦ c₀ * g v
  refine ⟨ψ, c₀, ⟨?_, ?_, ?_, ?_⟩, ?_, inv_pos.mpr hg_int_pos, ?_⟩
  · exact contDiff_const.mul hg_cont
  · exact hg_supp.mul_left
  · intro v; exact mul_nonneg (inv_nonneg.mpr hg_int_pos.le) (hg_nn v)
  · simp only [ψ, integral_const_mul, c₀]
    exact inv_mul_cancel₀ hg_int_pos.ne'
  · intro v; simp only [ψ, g, neg_neg, add_comm]
  · intro v hv; simp only [ψ, hg_one v hv, mul_one, le_refl]

private lemma spatialCube_measure_le_of_ballBound {k m : ℕ} {j : ℕ}
    {μ : Measure (Z k m)} {s C_σ : ℝ} (hC : 0 ≤ C_σ)
    (hball : BallBoundAt μ s C_σ ((2 : ℝ) ^ (-(j : ℤ))))
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    μ (spatialCube j q) ≤
      ENNReal.ofReal (((max k m + 1 : ℕ) : ℝ) ^ (k + m) * C_σ * ((2 : ℝ) ^ (-(j : ℤ))) ^ s) := by
  let S : ℕ := max k m + 1
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  set r : ℝ := (2 : ℝ) ^ (-(j : ℤ))
  have hrpos : 0 < r := by positivity
  let idx1 : Finset (Fin k → Fin S) := Finset.univ
  let idx2 : Finset (Fin m → Fin S) := Finset.univ
  let center : (Fin k → Fin S) × (Fin m → Fin S) → Z k m := fun a ↦
    (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + ((a.1 i : ℕ) : ℝ) / (S : ℝ)) * r,
     WithLp.toLp 2 fun i ↦ ((q.2 i : ℝ) + ((a.2 i : ℕ) : ℝ) / (S : ℝ)) * r)
  have hcov : spatialCube j q ⊆ ⋃ a ∈ (idx1 ×ˢ idx2), Metric.closedBall (center a) r := by
    intro x hx
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2jr : (2 : ℝ) ^ j * r = 1 := by
      simp [r, zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
    have hpick : ∀ (t : ℝ) (n : ℤ), ⌊(2 : ℝ) ^ j * t⌋ = n →
        ∃ a : Fin S, |t - ((n : ℝ) + ((a : ℕ) : ℝ) / (S : ℝ)) * r| ≤ r / (S : ℝ) := by
      intro t n hn
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ j * t := hn ▸ Int.floor_le _
      have h2 : (2 : ℝ) ^ j * t < (n : ℝ) + 1 := hn ▸ Int.lt_floor_add_one _
      set u : ℝ := (2 : ℝ) ^ j * t - (n : ℝ)
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u < 1 := by linarith
      set idx : ℕ := ⌊(S : ℝ) * u⌋₊
      have hidx_lt : idx < S := by
        have hlt : (S : ℝ) * u < (S : ℝ) := by nlinarith
        exact (Nat.floor_lt (mul_nonneg hSpos.le hu0)).mpr hlt
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      have hfl1 : (idx : ℝ) ≤ (S : ℝ) * u := Nat.floor_le (mul_nonneg hSpos.le hu0)
      have hfl2 : (S : ℝ) * u < (idx : ℝ) + 1 := Nat.lt_floor_add_one ((S : ℝ) * u)
      have habs : |u - (idx : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by
        rw [abs_le]
        constructor
        · have : (idx : ℝ) / (S : ℝ) ≤ u :=
            (div_le_iff₀ hSpos).mpr (by linarith [mul_comm (S : ℝ) u])
          linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]
        · have hlt_div : u < ((idx : ℝ) + 1) / (S : ℝ) :=
            (lt_div_iff₀ hSpos).mpr (by linarith [mul_comm (S : ℝ) u])
          have hsplit : ((idx : ℝ) + 1) / (S : ℝ) = (idx : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by ring
          linarith
      have heq : t - ((n : ℝ) + (idx : ℝ) / (S : ℝ)) * r = (u - (idx : ℝ) / (S : ℝ)) * r := by
        have ht : t = ((2 : ℝ) ^ j * t) * r := by
          calc t = ((2 : ℝ) ^ j * r) * t := by rw [h2jr, one_mul]
            _ = ((2 : ℝ) ^ j * t) * r := by ring
        calc t - ((n : ℝ) + (idx : ℝ) / (S : ℝ)) * r
            = ((2 : ℝ) ^ j * t - (n : ℝ) - (idx : ℝ) / (S : ℝ)) * r := by
              conv_lhs => rw [ht]
              ring
          _ = (u - (idx : ℝ) / (S : ℝ)) * r := by rfl
      rw [heq, abs_mul, abs_of_pos hrpos]
      calc |u - (idx : ℝ) / (S : ℝ)| * r ≤ (1 / (S : ℝ)) * r := by gcongr
        _ = r / (S : ℝ) := by ring
    have hx1 : ∀ i : Fin k, ∃ a : Fin S,
        |x.1 i - ((q.1 i : ℝ) + ((a : ℕ) : ℝ) / (S : ℝ)) * r| ≤ r / (S : ℝ) :=
      fun i ↦ hpick (x.1 i) (q.1 i) (congrFun (congrArg Prod.fst hx) i)
    have hx2 : ∀ i : Fin m, ∃ a : Fin S,
        |x.2 i - ((q.2 i : ℝ) + ((a : ℕ) : ℝ) / (S : ℝ)) * r| ≤ r / (S : ℝ) :=
      fun i ↦ hpick (x.2 i) (q.2 i) (congrFun (congrArg Prod.snd hx) i)
    choose a1 ha1 using hx1
    choose a2 ha2 using hx2
    refine mem_iUnion₂.mpr ⟨(a1, a2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin k, ‖(x.1 - (center (a1, a2)).1) i‖ ^ 2 ≤ r ^ 2 := by
        calc ∑ i : Fin k, ‖(x.1 - (center (a1, a2)).1) i‖ ^ 2
            ≤ ∑ _i : Fin k, (r / (S : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h := ha1 i
              simpa [center, Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x.1 i - ((q.1 i : ℝ) + ((a1 i : ℕ) : ℝ) / (S : ℝ)) * r)]) h
          _ = (k : ℝ) * (r / (S : ℝ)) ^ 2 := by simp
          _ ≤ (S : ℝ) ^ 2 * (r / (S : ℝ)) ^ 2 := by
              gcongr
              have hkS : (k : ℝ) ≤ (S : ℝ) := by exact_mod_cast (le_trans (le_max_left k m) (Nat.le_succ _))
              have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.succ_pos _
              nlinarith
          _ = r ^ 2 := by field_simp [hSpos.ne']
      calc √(∑ i : Fin k, ‖(x.1 - (center (a1, a2)).1) i‖ ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt hsq
        _ = r := Real.sqrt_sq hrpos.le
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin m, ‖(x.2 - (center (a1, a2)).2) i‖ ^ 2 ≤ r ^ 2 := by
        calc ∑ i : Fin m, ‖(x.2 - (center (a1, a2)).2) i‖ ^ 2
            ≤ ∑ _i : Fin m, (r / (S : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h := ha2 i
              simpa [center, Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x.2 i - ((q.2 i : ℝ) + ((a2 i : ℕ) : ℝ) / (S : ℝ)) * r)]) h
          _ = (m : ℝ) * (r / (S : ℝ)) ^ 2 := by simp
          _ ≤ (S : ℝ) ^ 2 * (r / (S : ℝ)) ^ 2 := by
              gcongr
              have hmS : (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast (le_trans (le_max_right k m) (Nat.le_succ _))
              have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.succ_pos _
              nlinarith
          _ = r ^ 2 := by field_simp [hSpos.ne']
      calc √(∑ i : Fin m, ‖(x.2 - (center (a1, a2)).2) i‖ ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt hsq
        _ = r := Real.sqrt_sq hrpos.le
  have hcard : (((idx1 ×ˢ idx2).card : ℕ) : ℝ) = ((S : ℝ)) ^ (k + m) := by
    simp only [idx1, idx2, Finset.card_product, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Nat.cast_mul, Nat.cast_pow, pow_add]
  calc μ (spatialCube j q)
      ≤ μ (⋃ a ∈ (idx1 ×ˢ idx2), Metric.closedBall (center a) r) := measure_mono hcov
    _ ≤ ∑ a ∈ (idx1 ×ˢ idx2), μ (Metric.closedBall (center a) r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ (idx1 ×ˢ idx2), ENNReal.ofReal (C_σ * r ^ s) :=
        Finset.sum_le_sum fun a _ ↦ hball (center a)
    _ = ((idx1 ×ˢ idx2).card : ℝ≥0∞) * ENNReal.ofReal (C_σ * r ^ s) := by simp
    _ = ENNReal.ofReal (((S : ℝ)) ^ (k + m) * C_σ * r ^ s) := by
        rw [← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]

/-- **Positive cell comparison (*Affine sections of small Hausdorff or packing dimension* `(2.3)`).**
For any spatial source measure `μ_src` and any family `(ξ, σ)` on a bounded chart with
`f_r ≤ C_σ r^s`, choosing an even smooth compactly supported probability density `ψ` bounded
below by `c₀ > 0` on a sufficiently large ball (depending on `k, m, B_chart`), at every dyadic
scale `r = 2⁻ʲ` we have
`∫ μ_src(Q_x) * ν_A(R_{P_A x}) dΓ(A, x) ≤ C * r^{s + m} * ∫ [ψ_r * (P_A)_# μ_src](u) dΛ(A, u)`. -/
theorem positive_cell_comparison {k m : ℕ} {B_chart : ℝ} (hB : 0 < B_chart) :
    ∃ (ψ : E m → ℝ) (C_cmp : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧ 0 < C_cmp ∧
      ∀ (j : ℕ) (μ_src : Measure (Z k m)) (ξ : Measure (Mat k m))
        (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
        [ProbabilityTheory.IsSFiniteKernel σ]
        (s C_σ : ℝ), 0 ≤ C_σ →
        IsFiniteMeasure μ_src → IsFiniteMeasure ξ →
        ξ (matBox k m B_chart)ᶜ = 0 →
        (∀ᵐ A ∂ξ, IsFiniteMeasure (σ A) ∧ BallBoundAt (σ A) s C_σ ((2 : ℝ) ^ (-(j : ℤ)))) →
        let r := (2 : ℝ) ^ (-(j : ℤ))
        ∫⁻ p, μ_src (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
            ∂(jointSpatialMeasure ξ σ)
          ≤ ENNReal.ofReal (C_cmp * C_σ * r ^ (s + (m : ℝ))) *
            ∫⁻ q, ENNReal.ofReal (mollifyProj ψ r μ_src q.1 q.2)
              ∂(jointOutputMeasure ξ (pushPAKernel σ)) := by
  let R_ψ : ℝ := (1 + B_chart * (k : ℝ) * Real.sqrt m) * Real.sqrt (max k m) + Real.sqrt m + 1
  have hRψ_pos : 0 < R_ψ := by positivity
  obtain ⟨ψ, c₀, hψ, hψ_even, hc₀_pos, hψ_lb⟩ := exists_even_smoothProbDensity_pos_on_ball m hRψ_pos
  let N_cov : ℝ := ((max k m + 1 : ℕ) : ℝ) ^ (k + m)
  refine ⟨ψ, N_cov / c₀, hψ, hψ_even, by positivity, ?_⟩
  intro j μ_src ξ σ hσ_sf s C_σ hCσ hμ_fin hξ_fin hξ_supp hσ_ae
  intro r
  haveI : IsFiniteMeasure μ_src := hμ_fin
  haveI : IsFiniteMeasure ξ := hξ_fin
  have hrpos : 0 < r := by positivity
  have hPA_lip : ∀ A ∈ matBox k m B_chart, ∀ x y : Z k m,
      ‖PA A x - PA A y‖ ≤ (1 + B_chart * (k : ℝ) * Real.sqrt m) * dist x y := by
    intro A hA x y
    have hdiff : PA A x - PA A y = (x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1) := by
      simp [PA, map_sub]; abel
    rw [hdiff]
    have h1 : ‖x.2 - y.2‖ ≤ dist x y := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
    have h2 : ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ ≤ B_chart * (k : ℝ) * Real.sqrt m * dist x y := by
      rw [EuclideanSpace.norm_eq]
      have hcoord : ∀ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ≤ B_chart * (k : ℝ) * dist x y := by
        intro i
        change |∑ l : Fin k, A i l * (x.1 - y.1) l| ≤ B_chart * (k : ℝ) * dist x y
        calc |∑ l : Fin k, A i l * (x.1 - y.1) l|
            ≤ ∑ l : Fin k, |A i l * (x.1 - y.1) l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin k, B_chart * dist x y := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              rw [abs_mul]
              have hAil : |A i l| ≤ B_chart := hA i l
              have hyl : |(x.1 - y.1) l| ≤ dist x y := by
                have hyl1 : ‖(x.1 - y.1) l‖ ≤ ‖x.1 - y.1‖ := PiLp.norm_apply_le (x.1 - y.1) l
                have hyl2 : ‖x.1 - y.1‖ ≤ dist x y := by
                  rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
                simpa [Real.norm_eq_abs] using hyl1.trans hyl2
              exact mul_le_mul hAil hyl (abs_nonneg _) hB.le
          _ = B_chart * (k : ℝ) * dist x y := by simp; ring
      have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2 ≤
          (m : ℝ) * (B_chart * (k : ℝ) * dist x y) ^ 2 := by
        calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2
            ≤ ∑ _i : Fin m, (B_chart * (k : ℝ) * dist x y) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
          _ = _ := by simp
      calc √(∑ i : Fin m, ‖(Matrix.toEuclideanLin A (x.1 - y.1)) i‖ ^ 2)
          ≤ √((m : ℝ) * (B_chart * (k : ℝ) * dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt m * (B_chart * (k : ℝ) * dist x y) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
        _ = B_chart * (k : ℝ) * Real.sqrt m * dist x y := by ring
    calc ‖(x.2 - y.2) - Matrix.toEuclideanLin A (x.1 - y.1)‖
        ≤ ‖x.2 - y.2‖ + ‖Matrix.toEuclideanLin A (x.1 - y.1)‖ := norm_sub_le _ _
      _ ≤ dist x y + B_chart * (k : ℝ) * Real.sqrt m * dist x y := add_le_add h1 h2
      _ = (1 + B_chart * (k : ℝ) * Real.sqrt m) * dist x y := by ring
  -- Measurability of LHS and RHS integrands
  have hLHS_meas : Measurable (fun p : Mat k m × Z k m ↦
      μ_src (spatialCube j (spatialCell j p.2)) *
        pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))) := by
    have h1 : Measurable (fun p : Mat k m × Z k m ↦ μ_src (spatialCube j (spatialCell j p.2))) :=
      (measurable_of_countable (fun q ↦ μ_src (spatialCube j q))).comp
        ((measurable_spatialCell j).comp measurable_snd)
    have h2 : Measurable (fun p : Mat k m × Z k m ↦
        pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))) := by
      have heq : (fun p : Mat k m × Z k m ↦
          pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))) =
          fun p ↦ ⨆ s : Finset (Fin m → ℤ), ∑ q_o ∈ s,
            (outputCube j q_o).indicator (fun _ ↦ pushPAKernel σ p.1 (outputCube j q_o)) (PA p.1 p.2) := by
        funext p
        rw [← ENNReal.tsum_eq_iSup_sum, tsum_eq_single (outputCell j (PA p.1 p.2))]
        · simp [Set.indicator, outputCube]
        · intro q_o hne; simp [Set.indicator, outputCube, hne.symm]
      rw [heq]
      refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun q_o _ ↦ ?_
      have hm_set : MeasurableSet {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube j q_o} :=
        continuous_PA.measurable (measurableSet_outputCube j q_o)
      have hm_val : Measurable (fun p : Mat k m × Z k m ↦ pushPAKernel σ p.1 (outputCube j q_o)) :=
        ((pushPAKernel σ).measurable_coe (measurableSet_outputCube j q_o)).comp measurable_fst
      exact hm_val.indicator hm_set
    exact h1.mul h2
  have hψ_bdd : ∃ M : ℝ, ∀ v : E m, |ψ v| ≤ M := by
    obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
    exact ⟨M, fun v ↦ by simpa [Real.norm_eq_abs] using hM v⟩
  have hRHS_meas : Measurable (fun q : Mat k m × E m ↦ ENNReal.ofReal (mollifyProj ψ r μ_src q.1 q.2)) := by
    have hcont2 : Continuous (fun p : (Mat k m × E m) × Z k m ↦
        dilate m ψ r (p.1.2 - PA p.1.1 p.2)) :=
      continuous_const.mul (hψ.1.continuous.comp (((continuous_snd.comp continuous_fst).sub
        (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).const_smul r⁻¹))
    exact ENNReal.continuous_ofReal.measurable.comp
      hcont2.stronglyMeasurable.integral_prod_right.measurable
  rw [lintegral_jointSpatialMeasure ξ σ hLHS_meas,
    lintegral_jointOutputMeasure ξ (pushPAKernel σ) hRHS_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hξ_ae_box : ∀ᵐ A ∂ξ, A ∈ matBox k m B_chart := by
    rw [ae_iff]; exact hξ_supp
  refine lintegral_mono_ae ?_
  filter_upwards [hξ_ae_box, hσ_ae] with A hA ⟨hσA_fin, hσA_ball⟩
  have hPA_A : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  -- Split LHS at fixed A over (q, q_o)
  have hpart_x : ∀ (f : Z k m → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(σ A) =
        ∑' q : (Fin k → ℤ) × (Fin m → ℤ),
          ∑' q_o : Fin m → ℤ,
            ∫⁻ x in spatialCube j q ∩ PA A ⁻¹' outputCube j q_o, f x ∂(σ A) := by
    intro f hf
    have hdisj1 : Pairwise (Function.onFun Disjoint fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ spatialCube j q) :=
      fun _ _ h ↦ spatialCube_disjoint h
    have hunion1 : (⋃ q : (Fin k → ℤ) × (Fin m → ℤ), spatialCube j q) = univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨spatialCell j x, rfl⟩
    rw [← setLIntegral_univ, ← hunion1, lintegral_iUnion (fun q ↦ measurableSet_spatialCube j q) hdisj1]
    congr 1; funext q
    have hdisj2 : Pairwise (Function.onFun Disjoint fun q_o : Fin m → ℤ ↦
        spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) :=
      fun _ _ h ↦ (Disjoint.preimage (PA A) (outputCube_disjoint h)).mono inter_subset_right inter_subset_right
    have hunion2 : (⋃ q_o : Fin m → ℤ, spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) = spatialCube j q := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, outputCube, mem_setOf_eq]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨outputCell j (PA A x), hx, rfl⟩⟩
    conv_lhs => rw [← hunion2]
    rw [lintegral_iUnion (fun q_o ↦ (measurableSet_spatialCube j q).inter
      (hPA_A (measurableSet_outputCube j q_o))) hdisj2]
  have hLHS_A_meas : Measurable (fun x : Z k m ↦
      μ_src (spatialCube j (spatialCell j x)) *
        pushPAKernel σ A (outputCube j (outputCell j (PA A x)))) :=
    hLHS_meas.comp measurable_prodMk_left
  rw [hpart_x _ hLHS_A_meas]
  have hterm : ∀ q q_o,
      ∫⁻ x in spatialCube j q ∩ PA A ⁻¹' outputCube j q_o,
          μ_src (spatialCube j (spatialCell j x)) *
            pushPAKernel σ A (outputCube j (outputCell j (PA A x))) ∂(σ A)
        = σ A (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) *
            (μ_src (spatialCube j q) * pushPAKernel σ A (outputCube j q_o)) := by
    intro q q_o
    have hconst : ∀ x ∈ spatialCube j q ∩ PA A ⁻¹' outputCube j q_o,
        μ_src (spatialCube j (spatialCell j x)) *
          pushPAKernel σ A (outputCube j (outputCell j (PA A x))) =
        μ_src (spatialCube j q) * pushPAKernel σ A (outputCube j q_o) := by
      rintro x ⟨hx1, hx2⟩
      rw [show spatialCell j x = q from hx1, show outputCell j (PA A x) = q_o from hx2]
    rw [setLIntegral_congr_fun ((measurableSet_spatialCube j q).inter
      (hPA_A (measurableSet_outputCube j q_o))) hconst,
      setLIntegral_const, mul_comm]
  simp_rw [hterm]
  -- Bound each occupied pair using spatialCube_measure_le_of_ballBound
  let U : (Fin m → ℤ) → Set (Z k m) := fun q_o ↦
    ⋃ (q : (Fin k → ℤ) × (Fin m → ℤ))
      (_ : (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o).Nonempty), spatialCube j q
  have hU_meas : ∀ q_o, MeasurableSet (U q_o) := fun q_o ↦
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_spatialCube j q
  classical
  have hU_mu : ∀ q_o, μ_src (U q_o) =
      ∑' q : (Fin k → ℤ) × (Fin m → ℤ),
        if (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o).Nonempty then μ_src (spatialCube j q) else 0 := by
    intro q_o
    have hdisj : Pairwise (Function.onFun Disjoint fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦
        ⋃ (_ : (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o).Nonempty), spatialCube j q) :=
      fun q₁ q₂ hne ↦ (spatialCube_disjoint hne).mono (iUnion_subset fun _ ↦ Subset.rfl)
        (iUnion_subset fun _ ↦ Subset.rfl)
    rw [measure_iUnion hdisj (fun q ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_spatialCube j q)]
    congr 1; funext q
    by_cases hne : (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o).Nonempty
    · simp [hne]
    · simp [hne]
  have hstep1 : (∑' q, ∑' q_o, σ A (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) *
      (μ_src (spatialCube j q) * pushPAKernel σ A (outputCube j q_o)))
      ≤ ENNReal.ofReal (N_cov * C_σ * r ^ s) *
          ∑' q_o, pushPAKernel σ A (outputCube j q_o) * μ_src (U q_o) := by
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q_o ↦ ?_
    rw [hU_mu q_o, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q ↦ ?_
    by_cases hne : (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o).Nonempty
    · simp only [hne, ↓reduceIte]
      have hle : σ A (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) ≤
          ENNReal.ofReal (N_cov * C_σ * r ^ s) :=
        (measure_mono inter_subset_left).trans (spatialCube_measure_le_of_ballBound hCσ hσA_ball q)
      calc σ A (spatialCube j q ∩ PA A ⁻¹' outputCube j q_o) *
            (μ_src (spatialCube j q) * pushPAKernel σ A (outputCube j q_o))
          ≤ ENNReal.ofReal (N_cov * C_σ * r ^ s) *
            (μ_src (spatialCube j q) * pushPAKernel σ A (outputCube j q_o)) := by gcongr
        _ = ENNReal.ofReal (N_cov * C_σ * r ^ s) *
            (pushPAKernel σ A (outputCube j q_o) * μ_src (spatialCube j q)) := by ring
    · have hempty : spatialCube j q ∩ PA A ⁻¹' outputCube j q_o = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      simp [hne, hempty]
  -- Lower bound mollifyProj on each outputCube j q_o by c₀ * r^{-m} * μ_src (U q_o)
  have hstep2 : ∀ q_o, ∀ u ∈ outputCube j q_o,
      ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) * μ_src (U q_o) ≤
        ENNReal.ofReal (mollifyProj ψ r μ_src A u) := by
    intro q_o u hu
    rcases hψ_bdd with ⟨M, hM⟩
    have hint : Integrable (fun x : Z k m ↦ dilate m ψ r (u - PA A x)) μ_src := by
      have hc : Continuous (fun x : Z k m ↦ dilate m ψ r (u - PA A x)) :=
        continuous_const.mul (hψ.1.continuous.comp ((continuous_const.sub
          (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul r⁻¹))
      refine Integrable.of_bound hc.aestronglyMeasurable (r ^ (-(m : ℝ)) * M) ?_
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, dilate, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    have hnn : ∀ x : Z k m, 0 ≤ dilate m ψ r (u - PA A x) := fun x ↦
      mul_nonneg (by positivity) (hψ.2.2.1 _)
    have hmoll_eq : ENNReal.ofReal (mollifyProj ψ r μ_src A u) =
        ∫⁻ x, ENNReal.ofReal (dilate m ψ r (u - PA A x)) ∂μ_src := by
      rw [mollifyProj, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    rw [hmoll_eq]
    calc ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) * μ_src (U q_o)
        = ∫⁻ _x in U q_o, ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) ∂μ_src := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in U q_o, ENNReal.ofReal (dilate m ψ r (u - PA A x)) ∂μ_src := by
          refine setLIntegral_mono' (hU_meas q_o) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          rcases mem_iUnion₂.mp hx with ⟨q, ⟨x₀, hx₀q, hx₀o⟩, hxq⟩
          have hdx : dist x₀ x ≤ Real.sqrt (max k m) * r := spatialCube_dist_le hx₀q hxq
          have hdu : dist u (PA A x₀) ≤ Real.sqrt m * r := outputCube_dist_le hu hx₀o
          have hPA_diff : ‖PA A x₀ - PA A x‖ ≤
              (1 + B_chart * (k : ℝ) * Real.sqrt m) * (Real.sqrt (max k m) * r) :=
            (hPA_lip A hA x₀ x).trans (mul_le_mul_of_nonneg_left hdx (by positivity))
          have hnorm : ‖r⁻¹ • (u - PA A x)‖ ≤ R_ψ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
            have htri : ‖u - PA A x‖ ≤ ‖u - PA A x₀‖ + ‖PA A x₀ - PA A x‖ := by
              have : u - PA A x = (u - PA A x₀) + (PA A x₀ - PA A x) := by abel
              rw [this]; exact norm_add_le _ _
            have htot : ‖u - PA A x‖ ≤ R_ψ * r := by
              rw [dist_eq_norm] at hdu
              have : R_ψ * r = ((1 + B_chart * (k : ℝ) * Real.sqrt m) * Real.sqrt (max k m) +
                  Real.sqrt m + 1) * r := rfl
              nlinarith
            calc r⁻¹ * ‖u - PA A x‖ ≤ r⁻¹ * (R_ψ * r) := by gcongr
              _ = R_ψ := by field_simp [hrpos.ne']
          have hψ_ge : c₀ ≤ ψ (r⁻¹ • (u - PA A x)) :=
            hψ_lb _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm)
          unfold dilate
          rw [mul_comm c₀]
          exact mul_le_mul_of_nonneg_left hψ_ge (by positivity)
      _ ≤ ∫⁻ x, ENNReal.ofReal (dilate m ψ r (u - PA A x)) ∂μ_src :=
          setLIntegral_le_lintegral _ _
  have hstep3 : ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) *
      (∑' q_o, pushPAKernel σ A (outputCube j q_o) * μ_src (U q_o))
      ≤ ∫⁻ u, ENNReal.ofReal (mollifyProj ψ r μ_src A u) ∂(pushPAKernel σ A) := by
    have hdisj : Pairwise (Function.onFun Disjoint fun q_o : Fin m → ℤ ↦ outputCube j q_o) :=
      fun _ _ h ↦ outputCube_disjoint h
    have hunion : (⋃ q_o : Fin m → ℤ, outputCube j q_o) = univ := by
      ext u; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨outputCell j u, rfl⟩
    rw [← setLIntegral_univ, ← hunion,
      lintegral_iUnion (fun q_o ↦ measurableSet_outputCube j q_o) hdisj,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q_o ↦ ?_
    calc ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) * (pushPAKernel σ A (outputCube j q_o) * μ_src (U q_o))
        = (ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) * μ_src (U q_o)) *
            pushPAKernel σ A (outputCube j q_o) := by ring
      _ = ∫⁻ _u in outputCube j q_o, ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) * μ_src (U q_o)
            ∂(pushPAKernel σ A) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in outputCube j q_o, ENNReal.ofReal (mollifyProj ψ r μ_src A u)
            ∂(pushPAKernel σ A) := setLIntegral_mono' (measurableSet_outputCube j q_o) (hstep2 q_o)
  have hfac : ENNReal.ofReal (N_cov / c₀ * C_σ * r ^ (s + (m : ℝ))) *
      ENNReal.ofReal (c₀ * r ^ (-(m : ℝ))) = ENNReal.ofReal (N_cov * C_σ * r ^ s) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_add hrpos]
    have hrm : r ^ (m : ℝ) * r ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_add hrpos, add_neg_cancel, Real.rpow_zero]
    have hmul : N_cov / c₀ * C_σ * (r ^ s * r ^ (m : ℝ)) * (c₀ * r ^ (-(m : ℝ))) =
        N_cov * C_σ * r ^ s * (c₀ / c₀) * (r ^ (m : ℝ) * r ^ (-(m : ℝ))) := by ring
    rw [hmul, div_self hc₀_pos.ne', hrm, mul_one, mul_one]
  have hinv_cancel : ENNReal.ofReal (N_cov * C_σ * r ^ s) *
      (∑' q_o, pushPAKernel σ A (outputCube j q_o) * μ_src (U q_o))
      ≤ ENNReal.ofReal (N_cov / c₀ * C_σ * r ^ (s + (m : ℝ))) *
        ∫⁻ u, ENNReal.ofReal (mollifyProj ψ r μ_src A u) ∂(pushPAKernel σ A) := by
    rw [← hfac, mul_assoc]
    gcongr
  exact hstep1.trans hinv_cancel

/-! ### Dimension bounds, chart geometry, and violation upgrades -/

/-- Compact subsets of `ℝⁿ` have packing dimension at most `n` (and `dimH K ≤ packingDim K`). -/
theorem packingDim_le_finrank_E {n : ℕ} {K : Set (E n)} (hK : IsCompact K) :
    packingDim K ≤ (n : ℝ≥0∞) := by
  rw [packingDim_eq_metric]
  obtain ⟨R, hRsub⟩ := hK.isBounded.subset_closedBall (0 : E n)
  set R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_sub : K ⊆ Metric.closedBall (0 : E n) R' :=
    hRsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let Q : Set (E n) := {x : E n | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let c : E n := WithLp.toLp 2 (fun _ : Fin n ↦ R')
  let T : E n → E n := fun x ↦ (2 * R') • x - c
  have hT_lip : LipschitzWith ⟨2 * R', by positivity⟩ T := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hsub : T x - T y = (2 * R') • (x - y) := by simp [T, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl)
  have hcov : K ⊆ T '' Q := by
    intro x hx
    refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ (x i + R') / (2 * R')), ?_, ?_⟩
    · intro i
      have hxi : |x i| ≤ R' := by
        have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        have h2 : ‖x‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hx
        simpa [Real.norm_eq_abs] using h1.trans h2
      rw [abs_le] at hxi
      simp only [Set.mem_Icc, WithLp.ofLp_toLp]
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · exact (div_le_one (by positivity)).mpr (by linarith)
    · ext i
      simp only [T, c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      field_simp [hR'pos.ne']
      ring
  calc Metric.packingDim K
      ≤ Metric.packingDim (T '' Q) := Metric.packingDim_mono hcov
    _ ≤ Metric.packingDim Q := hT_lip.packingDim_image_le Q
    _ = (n : ℝ≥0∞) := MeasureTheory.packingDim_euclideanUnitCube n

theorem dimH_le_packingDim_E {n : ℕ} (A : Set (E n)) :
    dimH A ≤ packingDim A := by
  rw [packingDim_eq_metric]
  exact Metric.dimH_le_packingDim A

local instance instNormedAddCommGroupMatCLM {k m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedAddCommGroup (Mat k m →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceMatCLM {k m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedSpace ℝ (Mat k m →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace

local instance instNormedAddCommGroupProdMatCLM {k m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedAddCommGroup (Mat k m × E m →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceProdMatCLM {k m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedSpace ℝ (Mat k m × E m →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = σ j then (1 : ℝ) else 0

private def permOrth {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨permMat σ, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply, star_trivial,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ⁻¹ j)]
    · have h1 : σ (σ⁻¹ j) = j := Equiv.apply_symm_apply σ j
      rw [h1]
      by_cases hij : i = j <;> simp [hij]
    · intro b _ hb
      have hne : j ≠ σ b := fun h ↦ hb ((σ.eq_symm_apply).mpr h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem toEuclideanLin_permOrth_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : E n)
    (a : Fin n) :
    Matrix.toEuclideanLin (permOrth σ : Matrix (Fin n) (Fin n) ℝ) w (σ a) = w a := by
  change Matrix.mulVec (permMat σ) w.ofLp (σ a) = w a
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hne : σ a ≠ σ b := fun h ↦ hb (σ.injective h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem lipschitzWith_rotate {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    LipschitzWith 1 (rotate Q : Gr n k → Gr n k) := by
  refine LipschitzWith.of_dist_le_mul fun V W ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  change dist (rotate Q V).1.starProjection (rotate Q W).1.starProjection ≤
    dist V.1.starProjection W.1.starProjection
  rw [dist_eq_norm, dist_eq_norm, starProjection_rotate Q V, starProjection_rotate Q W]
  set U : E n →L[ℝ] E n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  set Us : E n →L[ℝ] E n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (star (Q : Matrix (Fin n) (Fin n) ℝ))
  have hU : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact ((orthIso Q).norm_map x).le
  have hUs : ‖Us‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hinv : U (Us x) = x := by
      have h1 := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin n) (Fin n) ℝ)
        (star (Q : Matrix (Fin n) (Fin n) ℝ))
      rw [Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.toLpLin_one] at h1
      exact (LinearMap.congr_fun h1 x).symm
    have h2 : ‖Us x‖ = ‖U (Us x)‖ := ((orthIso Q).norm_map (Us x)).symm
    rw [h2, hinv, one_mul]
  have hsub : U.comp (V.1.starProjection.comp Us) - U.comp (W.1.starProjection.comp Us) =
      U.comp ((V.1.starProjection - W.1.starProjection).comp Us) := by
    ext x; simp [ContinuousLinearMap.comp_apply, map_sub]
  rw [hsub]
  calc ‖U.comp ((V.1.starProjection - W.1.starProjection).comp Us)‖
      ≤ ‖U‖ * ‖(V.1.starProjection - W.1.starProjection).comp Us‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U‖ * (‖V.1.starProjection - W.1.starProjection‖ * ‖Us‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖V.1.starProjection - W.1.starProjection‖ * 1) := by gcongr
    _ = ‖V.1.starProjection - W.1.starProjection‖ := by ring

private theorem det_ne_zero_of_mulVec_injective {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := by
  have hbij : Function.Bijective (Matrix.toLin' A) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' A) hbij
  let B : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply (Matrix.toLin' : Matrix (Fin k) (Fin k) ℝ ≃ₗ[ℝ] _).injective
    apply LinearMap.ext
    intro v
    have h1 : Matrix.toLin' (A * B) v = (Matrix.toLin' A) ((Matrix.toLin' B) v) := by
      simp [Matrix.toLin'_mul]
    have h2 : Matrix.toLin' B v = e.symm v := by
      simp [B]
    have h3 : (Matrix.toLin' A) (e.symm v) = v := e.apply_symm_apply v
    rw [h1, h2, h3]
    simp
  intro h0
  have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private def graphColMat {m k : ℕ} (A : Mat k m) : Matrix (Fin (m + k)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun r ↦ A r j) (fun s ↦ if s = j then (1 : ℝ) else 0) i

private def graphGram {m k : ℕ} (A : Mat k m) : Matrix (Fin k) (Fin k) ℝ :=
  (graphColMat A).transpose * graphColMat A

private theorem graphGram_det_ne_zero {m k : ℕ} (A : Mat k m) : (graphGram A).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_injective fun u v huv ↦ ?_
  set w : Fin k → ℝ := u - v
  have hw0 : (graphGram A).mulVec w = 0 := by
    simp [w, Matrix.mulVec_sub, huv]
  have hdot0 : dotProduct w ((graphGram A).mulVec w) = 0 := by
    simp [hw0]
  have hsum0 : ∑ i : Fin (m + k), ((graphColMat A).mulVec w i) ^ 2 = 0 := by
    have h1 : dotProduct w ((graphGram A).mulVec w) =
        dotProduct ((graphColMat A).mulVec w) ((graphColMat A).mulVec w) := by
      simp only [graphGram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [h1] at hdot0
    simpa [dotProduct, sq] using hdot0
  have hall0 : ∀ i : Fin (m + k), (graphColMat A).mulVec w i = 0 := fun i ↦ by
    have hsq : ((graphColMat A).mulVec w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  ext s
  have hs := hall0 (Fin.natAdd m s)
  simp only [Matrix.mulVec, dotProduct, graphColMat, Matrix.of_apply, Fin.addCases_right,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hs
  exact sub_eq_zero.mp hs

private def graphProjMat {m k : ℕ} (A : Mat k m) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  graphColMat A * ((graphGram A).det⁻¹ • (graphGram A).adjugate) * (graphColMat A).transpose

private theorem graphProjMat_eq_starProjection {m k : ℕ} (A : Mat k m) :
    Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (graphProjMat A) =
      (graphSubspace A).1.starProjection := by
  have hdet : (graphGram A).det ≠ 0 := graphGram_det_ne_zero A
  have hgram_inv : ((graphGram A).det⁻¹ • (graphGram A).adjugate) * graphGram A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hcol_eq : ∀ y : E k,
      Matrix.toEuclideanLin (graphColMat A) y = glueMK m k (y, Matrix.toEuclideanLin A y) := by
    intro y
    ext i
    refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) i
    · simp only [glueMK, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.append_left]
      change Matrix.mulVec (graphColMat A) y.ofLp (Fin.castAdd k r) = Matrix.mulVec A y.ofLp r
      simp [Matrix.mulVec, dotProduct, graphColMat]
    · simp only [glueMK, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.append_right]
      change Matrix.mulVec (graphColMat A) y.ofLp (Fin.natAdd m s) = y.ofLp s
      simp [Matrix.mulVec, dotProduct, graphColMat]
  ext1 x
  set V := (graphSubspace A).1
  set v : E (m + k) := V.starProjection x
  set w : E (m + k) := x - v
  have hv_mem : v ∈ V := Submodule.starProjection_apply_mem V x
  have hw_orth : w ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hTv : Matrix.toEuclideanLin (graphProjMat A) v = v := by
    rcases hv_mem with ⟨y, hy⟩
    have hy' : v = Matrix.toEuclideanLin (graphColMat A) y := by
      have h1 : glueMK m k (y, Matrix.toEuclideanLin A y) = v := hy
      rw [← h1, hcol_eq y]
    rw [hy']
    ext i
    change Matrix.mulVec (graphProjMat A) (Matrix.mulVec (graphColMat A) y.ofLp) i =
      Matrix.mulVec (graphColMat A) y.ofLp i
    rw [Matrix.mulVec_mulVec]
    have hmul : graphProjMat A * graphColMat A = graphColMat A := by
      unfold graphProjMat
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      change graphColMat A * (((graphGram A).det⁻¹ • (graphGram A).adjugate) * graphGram A) =
        graphColMat A
      rw [hgram_inv, Matrix.mul_one]
    rw [hmul]
  have hTw : Matrix.toEuclideanLin (graphProjMat A) w = 0 := by
    have htr : Matrix.mulVec (graphColMat A).transpose w.ofLp = 0 := by
      ext j
      have hj_mem : Matrix.toEuclideanLin (graphColMat A) (EuclideanSpace.single j (1 : ℝ)) ∈ V := by
        rw [hcol_eq]
        exact ⟨EuclideanSpace.single j (1 : ℝ), rfl⟩
      have h0 : inner ℝ (Matrix.toEuclideanLin (graphColMat A) (EuclideanSpace.single j (1 : ℝ))) w = 0 :=
        Submodule.inner_right_of_mem_orthogonal hj_mem hw_orth
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, star_trivial] at h0 ⊢
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change graphColMat A i j * w i =
        w i * Matrix.mulVec (graphColMat A) (EuclideanSpace.single j (1 : ℝ)).ofLp i
      have hsingle : Matrix.mulVec (graphColMat A) (EuclideanSpace.single j (1 : ℝ)).ofLp i =
          graphColMat A i j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single, PiLp.single_apply]
        · intro c _ hc
          simp [EuclideanSpace.single, PiLp.single_apply, hc]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle, mul_comm]
    ext i
    change Matrix.mulVec (graphProjMat A) w.ofLp i = 0
    unfold graphProjMat
    rw [← Matrix.mulVec_mulVec, htr, Matrix.mulVec_zero, Pi.zero_apply]
  have hx : x = v + w := (add_sub_cancel v x).symm
  change Matrix.toEuclideanLin (graphProjMat A) x = v
  rw [hx, map_add, hTv, hTw, add_zero]

private theorem contDiff_finset_prod {ι : Type*} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : WithTop ℕ∞}
    (s : Finset ι) {f : ι → E' → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_graphProjMat_entry {m k : ℕ} (i j : Fin (m + k)) :
    ContDiff ℝ (1 : ℕ∞) (fun A : Mat k m ↦ graphProjMat A i j) := by
  have hcol : ∀ (a : Fin (m + k)) (b : Fin k), ContDiff ℝ (1 : ℕ∞) (fun A : Mat k m ↦ graphColMat A a b) := by
    intro a b
    refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) a
    · have heq : (fun A : Mat k m ↦ graphColMat A (Fin.castAdd k r) b) = fun A ↦ A r b := by
        funext A; simp [graphColMat]
      rw [heq]
      let ev : Mat k m →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦ A r b
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact ev.toContinuousLinearMap.contDiff
    · have heq : (fun A : Mat k m ↦ graphColMat A (Fin.natAdd m s) b) =
          fun _ ↦ if s = b then (1 : ℝ) else 0 := by
        funext A; simp [graphColMat]
      rw [heq]
      exact contDiff_const
  have hgram : ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun A : Mat k m ↦ graphGram A a b) := by
    intro a b
    have heq : (fun A : Mat k m ↦ graphGram A a b) =
        fun A ↦ ∑ l : Fin (m + k), graphColMat A l a * graphColMat A l b := by
      funext A; simp [graphGram, Matrix.mul_apply]
    rw [heq]
    exact ContDiff.sum fun l _ ↦ (hcol l a).mul (hcol l b)
  have hdet_of : ∀ (f : Mat k m → Matrix (Fin k) (Fin k) ℝ),
      (∀ a b, ContDiff ℝ (1 : ℕ∞) (fun A ↦ f A a b)) →
      ContDiff ℝ (1 : ℕ∞) (fun A ↦ (f A).det) := by
    intro f hf
    have heq : (fun A ↦ (f A).det) =
        fun A ↦ ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin k, f A (σ a) a := by
      funext A
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
      (contDiff_finset_prod Finset.univ fun a _ ↦ hf (σ a) a)
  have hdet : ContDiff ℝ (1 : ℕ∞) (fun A : Mat k m ↦ (graphGram A).det) :=
    hdet_of graphGram hgram
  have hadj : ∀ a b, ContDiff ℝ (1 : ℕ∞) (fun A : Mat k m ↦ (graphGram A).adjugate a b) := by
    intro a b
    have heq : (fun A : Mat k m ↦ (graphGram A).adjugate a b) =
        fun A ↦ ((graphGram A).updateRow b (Pi.single a (1 : ℝ))).det := by
      funext A
      rw [Matrix.adjugate_apply]
    rw [heq]
    refine hdet_of (fun A ↦ (graphGram A).updateRow b (Pi.single a (1 : ℝ))) fun r c ↦ ?_
    by_cases hr : r = b
    · subst hr
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne hr]
      exact hgram r c
  have hinv : ∀ a b, ContDiff ℝ (1 : ℕ∞)
      (fun A : Mat k m ↦ ((graphGram A).det⁻¹ • (graphGram A).adjugate) a b) := by
    intro a b
    exact (hdet.inv fun A ↦ graphGram_det_ne_zero A).mul (hadj a b)
  have heq : (fun A : Mat k m ↦ graphProjMat A i j) =
      fun A ↦ ∑ l : Fin k, (∑ r : Fin k, graphColMat A i r *
        ((graphGram A).det⁻¹ • (graphGram A).adjugate) r l) * graphColMat A j l := by
    funext A
    simp only [graphProjMat, Matrix.mul_apply, Matrix.transpose_apply]
  rw [heq]
  exact ContDiff.sum fun l _ ↦
    (ContDiff.sum fun r _ ↦ (hcol i r).mul (hinv r l)).mul (hcol j l)

private theorem lipschitzOnWith_graphSubspace_matBox (m k : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (graphSubspace (m := m) (k := k)) (matBox k m 1) := by
  have hbox_eq : matBox k m 1 = Set.pi Set.univ fun _ : Fin m ↦
      Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := by
    ext A
    constructor
    · intro hA i _ j _
      exact abs_le.mp (hA i j)
    · intro hA i j
      exact abs_le.mpr (hA i (Set.mem_univ i) j (Set.mem_univ j))
  have hbox_compact : IsCompact (matBox k m 1) := by
    rw [hbox_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_convex : Convex ℝ (matBox k m 1) := by
    rw [hbox_eq]
    exact convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1
  have hentry_lip : ∀ (i j : Fin (m + k)), ∃ C : ℝ≥0,
      LipschitzOnWith C (fun A : Mat k m ↦ graphProjMat A i j) (matBox k m 1) := by
    intro i j
    have hcd := contDiff_graphProjMat_entry (m := m) (k := k) i j
    have hcont : Continuous (fun A : Mat k m ↦
        ‖fderiv ℝ (fun B : Mat k m ↦ graphProjMat B i j) A‖) :=
      (hcd.continuous_fderiv (by simp)).norm
    obtain ⟨C, hC⟩ := hbox_compact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨Real.toNNReal (max C 0), ?_⟩
    refine hbox_convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun A _ ↦ hcd.differentiable (by simp) A) fun A hA ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact ((le_abs_self _).trans (hC A hA)).trans (le_max_left _ _)
  choose Cij hCij using hentry_lip
  set Cmat : ℝ≥0 := Finset.univ.sup fun p : Fin (m + k) × Fin (m + k) ↦ Cij p.1 p.2
  let K : ℝ≥0 := ((m + k : ℕ) : ℝ≥0) * Cmat
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro A hA B hB
  change dist (graphSubspace A).1.starProjection (graphSubspace B).1.starProjection ≤
    (K : ℝ) * dist A B
  rw [dist_eq_norm, ← graphProjMat_eq_starProjection A, ← graphProjMat_eq_starProjection B]
  have hsub : Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (graphProjMat A) -
      Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (graphProjMat B) =
      Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (graphProjMat A - graphProjMat B) := by
    ext x; simp [map_sub]
  rw [hsub]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (graphProjMat A - graphProjMat B) x‖ ≤ (K : ℝ) * dist A B * ‖x‖
  rw [EuclideanSpace.norm_eq]
  have hentry_le : ∀ i j, |(graphProjMat A - graphProjMat B) i j| ≤ (Cmat : ℝ) * dist A B := by
    intro i j
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hCij i j)) A hA B hB
    rw [Real.dist_eq] at h1
    have hle : (Cij i j : ℝ) ≤ (Cmat : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun p : Fin (m + k) × Fin (m + k) ↦ Cij p.1 p.2)
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  have hcoord' : ∀ i : Fin (m + k),
      ‖(Matrix.toEuclideanLin (graphProjMat A - graphProjMat B) x) i‖ ^ 2 ≤
        ((m + k : ℕ) : ℝ) * ((Cmat : ℝ) * dist A B) ^ 2 * ‖x‖ ^ 2 := by
    intro i
    change |∑ j : Fin (m + k), (graphProjMat A - graphProjMat B) i j * x j| ^ 2 ≤ _
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m + k))))
      (f := fun j ↦ |(graphProjMat A - graphProjMat B) i j * x j|)
    have h1 : |∑ j : Fin (m + k), (graphProjMat A - graphProjMat B) i j * x j| ^ 2 ≤
        (∑ j : Fin (m + k), |(graphProjMat A - graphProjMat B) i j * x j|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
    have h2 : ∑ j : Fin (m + k), |(graphProjMat A - graphProjMat B) i j * x j| ^ 2 ≤
        ((Cmat : ℝ) * dist A B) ^ 2 * ∑ j : Fin (m + k), ‖x j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, mul_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hentry_le i j) 2) (sq_nonneg _)
    have hnormsq : ∑ j : Fin (m + k), ‖x j‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc |∑ j : Fin (m + k), (graphProjMat A - graphProjMat B) i j * x j| ^ 2
        ≤ (∑ j : Fin (m + k), |(graphProjMat A - graphProjMat B) i j * x j|) ^ 2 := h1
      _ ≤ (Finset.univ : Finset (Fin (m + k))).card *
            ∑ j : Fin (m + k), |(graphProjMat A - graphProjMat B) i j * x j| ^ 2 := hcs
      _ ≤ ((m + k : ℕ) : ℝ) * (((Cmat : ℝ) * dist A B) ^ 2 * ‖x‖ ^ 2) := by
          rw [Finset.card_univ, Fintype.card_fin, ← hnormsq]
          exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((m + k : ℕ) : ℝ) * ((Cmat : ℝ) * dist A B) ^ 2 * ‖x‖ ^ 2 := by ring
  have hsum' : ∑ i : Fin (m + k), ‖(Matrix.toEuclideanLin (graphProjMat A - graphProjMat B) x) i‖ ^ 2 ≤
      (((K : ℝ) * dist A B) * ‖x‖) ^ 2 := by
    calc ∑ i : Fin (m + k), ‖(Matrix.toEuclideanLin (graphProjMat A - graphProjMat B) x) i‖ ^ 2
        ≤ ∑ _i : Fin (m + k), ((m + k : ℕ) : ℝ) * ((Cmat : ℝ) * dist A B) ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord' i
      _ = (((K : ℝ) * dist A B) * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K,
            NNReal.coe_mul, NNReal.coe_natCast]
          ring
  calc Real.sqrt (∑ i : Fin (m + k), ‖(Matrix.toEuclideanLin (graphProjMat A - graphProjMat B) x) i‖ ^ 2)
      ≤ Real.sqrt ((((K : ℝ) * dist A B) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsum'
    _ = (K : ℝ) * dist A B * ‖x‖ := Real.sqrt_sq (by positivity)

private theorem det_one_updateRow' {k : ℕ} (j : Fin k) (v : Fin k → ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ).updateRow j v).det = v j := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Matrix.updateRow_ne hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro σ _ hσ
    suffices hprod : ∏ i : Fin k, ((1 : Matrix (Fin k) (Fin k) ℝ).updateRow j v) (σ i) i = 0 by
      rw [hprod, smul_zero]
    have hex : ∃ i : Fin k, σ i ≠ j ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      by_cases hσj : σ i = j
      · by_contra hij
        have hσj_ne : σ j ≠ j := fun h ↦ hij (hσj.trans (σ.injective (hσj.trans h.symm)).symm)
        exact hσj_ne (hall j hσj_ne)
      · exact hall i hσj
    obtain ⟨i, hσj, hσi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [Matrix.updateRow_ne hσj, Matrix.one_apply_ne hσi]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem exists_perm_graphSubspace_of_Gr {m k : ℕ} (V : Gr (m + k) k) :
    ∃ (σ : Equiv.Perm (Fin (m + k))) (A : Mat k m),
      A ∈ matBox k m 1 ∧ rotate (permOrth σ) (graphSubspace A) = V := by
  let b : Module.Basis (Fin k) ℝ V.1 := Module.finBasisOfFinrankEq ℝ V.1 V.2
  let M : Matrix (Fin (m + k)) (Fin k) ℝ := Matrix.of fun i j ↦ (b j : E (m + k)) i
  let e₀ : Fin k ↪ Fin (m + k) := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  have hne_emb : (Finset.univ : Finset (Fin k ↪ Fin (m + k))).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  obtain ⟨e, _, he_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k ↪ Fin (m + k)))
      (fun f ↦ |(M.submatrix f id).det|) hne_emb
  have hcol_inj : Function.Injective M.mulVec := by
    intro u v huv
    have hsum : (∑ j : Fin k, u j • (b j : E (m + k))) = ∑ j : Fin k, v j • (b j : E (m + k)) := by
      ext i
      have hi := congrFun huv i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hi
      simpa [Finset.sum_apply, mul_comm] using hi
    have hV : (∑ j : Fin k, (u j - v j) • b j) = 0 := by
      apply Subtype.ext
      have hsub : (∑ j : Fin k, (u j - v j) • (b j : E (m + k))) =
          (∑ j : Fin k, u j • (b j : E (m + k))) - ∑ j : Fin k, v j • (b j : E (m + k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [hsub, hsum, sub_self]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent (u - v) hV j)
  have hrow_span : Submodule.span ℝ (Set.range (fun i : Fin (m + k) ↦ M i)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hsurj : Function.Surjective M.transpose.mulVec := by
      have h1 : LinearMap.range (Matrix.mulVecLin M.transpose) = ⊤ := by
        have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ :=
          LinearMap.ker_eq_bot.mpr hcol_inj
        have hfr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M)) = k := by
          have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
          rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
          exact h
        have hfrT : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M.transpose)) = k := by
          have htr : M.transpose.rank = M.rank := Matrix.rank_transpose M
          rw [Matrix.rank, Matrix.rank, Matrix.cRank, Matrix.cRank,
            ← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin] at htr
          exact htr.trans hfr
        exact Submodule.eq_top_of_finrank_eq (hfrT.trans (Module.finrank_fin_fun ℝ).symm)
      intro y
      have hy : y ∈ LinearMap.range (Matrix.mulVecLin M.transpose) := h1 ▸ Submodule.mem_top
      exact hy
    obtain ⟨c, hc⟩ := hsurj w
    have hw : w = ∑ i : Fin (m + k), c i • M i := by
      ext j
      have hj := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using hj.symm
    rw [hw]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdet_pos : 0 < |(M.submatrix e id).det| := by
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
      exists_linearIndependent ℝ (Set.range (fun i : Fin (m + k) ↦ M i))
    have hI_fin : I.Finite := (Set.finite_range (fun i : Fin (m + k) ↦ M i)).subset hI_sub
    haveI : Fintype I := hI_fin.fintype
    have hI_top : Submodule.span ℝ I = ⊤ := by rw [hI_span, hrow_span]
    have hcard_eq : Fintype.card I = k := by
      have h1 := finrank_span_eq_card hI_li
      rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hI_top, finrank_top,
        Module.finrank_fin_fun] at h1
      exact h1.symm
    let equivI : Fin k ≃ I := (Fintype.equivFinOfCardEq hcard_eq).symm
    have hchoose : ∀ j : Fin k, ∃ i : Fin (m + k), M i = (equivI j : Fin k → ℝ) := fun j ↦
      hI_sub (equivI j).2
    choose f hf using hchoose
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      apply equivI.injective
      apply Subtype.ext
      rw [← hf j₁, ← hf j₂, h]
    let e₁ : Fin k ↪ Fin (m + k) := ⟨f, hf_inj⟩
    have hli_f : LinearIndependent ℝ (fun j : Fin k ↦ M (e₁ j)) := by
      have heq : (fun j : Fin k ↦ M (e₁ j)) = (fun x : I ↦ (x : Fin k → ℝ)) ∘ equivI := by
        funext j; exact hf j
      rw [heq]
      exact hI_li.comp equivI equivI.injective
    have hdet_ne : (M.submatrix e₁ id).det ≠ 0 := by
      rw [← Matrix.det_transpose]
      refine det_ne_zero_of_mulVec_injective fun u v huv ↦ ?_
      have hsum : ∑ j : Fin k, (u j - v j) • M (e₁ j) = 0 := by
        ext c
        have hc := congrFun huv c
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
          id_eq] at hc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have : ∑ j : Fin k, (u j - v j) * M (e₁ j) c =
            (∑ j : Fin k, M (e₁ j) c * u j) - ∑ j : Fin k, M (e₁ j) c * v j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [this, hc, sub_self]
      ext j
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_f (u - v) hsum j)
    exact lt_of_lt_of_le (abs_pos.mpr hdet_ne) (he_max e₁ (Finset.mem_univ e₁))
  set Me : Matrix (Fin k) (Fin k) ℝ := M.submatrix e id
  have hMe_det : Me.det ≠ 0 := abs_pos.mp hdet_pos
  set MeInv : Matrix (Fin k) (Fin k) ℝ := Me.det⁻¹ • Me.adjugate
  have hMe_mul : Me * MeInv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hMe_det, one_smul]
  have hInv_mul : MeInv * Me = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hMe_det, one_smul]
  set N : Matrix (Fin (m + k)) (Fin k) ℝ := M * MeInv
  have hN_le : ∀ (r : Fin (m + k)) (j : Fin k), |N r j| ≤ 1 := by
    intro r j
    by_cases hr : r ∈ Set.range e
    · rcases hr with ⟨i, rfl⟩
      have hNi : N (e i) j = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
        change (Me * MeInv) i j = (1 : Matrix (Fin k) (Fin k) ℝ) i j
        rw [hMe_mul]
      rw [hNi]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · let f' : Fin k → Fin (m + k) := Function.update e j r
      have hf'_inj : Function.Injective f' := by
        intro a b hab
        by_cases ha : a = j <;> by_cases hb : b = j
        · exact ha.trans hb.symm
        · subst ha
          simp only [f', Function.update_self, Function.update_of_ne hb] at hab
          exact absurd ⟨b, hab.symm⟩ hr
        · subst hb
          simp only [f', Function.update_self, Function.update_of_ne ha] at hab
          exact absurd ⟨a, hab⟩ hr
        · simp only [f', Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact e.injective hab
      let e' : Fin k ↪ Fin (m + k) := ⟨f', hf'_inj⟩
      have hmul' : (M.submatrix e' id) * MeInv =
          (1 : Matrix (Fin k) (Fin k) ℝ).updateRow j (N r) := by
        ext a c
        by_cases ha : a = j
        · subst ha
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, e', f',
            Function.Embedding.coeFn_mk, Function.update_self, Matrix.updateRow_self, N]
        · simp only [Matrix.updateRow_ne ha]
          have h1 : ((M.submatrix e' id) * MeInv) a c = (Me * MeInv) a c := by
            simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, e', f',
              Function.Embedding.coeFn_mk, Function.update_of_ne ha, Me]
          rw [h1, hMe_mul]
      have hdet_eq : (M.submatrix e' id).det * MeInv.det = N r j := by
        rw [← Matrix.det_mul, hmul', det_one_updateRow']
      have hMeInv_det : Me.det * MeInv.det = 1 := by
        rw [← Matrix.det_mul, hMe_mul, Matrix.det_one]
      have hN_eq : |N r j| * |Me.det| = |(M.submatrix e' id).det| := by
        rw [← hdet_eq, abs_mul]
        have : |MeInv.det| * |Me.det| = 1 := by
          rw [← abs_mul, mul_comm, hMeInv_det, abs_one]
        calc |(M.submatrix e' id).det| * |MeInv.det| * |Me.det|
            = |(M.submatrix e' id).det| * (|MeInv.det| * |Me.det|) := by ring
          _ = |(M.submatrix e' id).det| := by rw [this, mul_one]
      have hle := he_max e' (Finset.mem_univ e')
      nlinarith [hdet_pos]
  have hcard_compl : Fintype.card ({x : Fin (m + k) // x ∉ Set.range e}) = m := by
    have h1 : Fintype.card {x : Fin (m + k) // x ∈ Set.range e} = k := by
      change Fintype.card (Set.range e) = k
      rw [Set.card_range_of_injective e.injective, Fintype.card_fin]
    have h2 : Fintype.card {x : Fin (m + k) // x ∉ Set.range e} +
        Fintype.card {x : Fin (m + k) // x ∈ Set.range e} = m + k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      exact Nat.sub_add_cancel (by
        have := Fintype.card_subtype_le (fun x : Fin (m + k) ↦ x ∈ Set.range e)
        simpa using this)
    omega
  let equivCompl : Fin m ≃ {x : Fin (m + k) // x ∉ Set.range e} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let g : Fin (m + k) → Fin (m + k) :=
    Fin.addCases (fun i : Fin m ↦ (equivCompl i : Fin (m + k))) (fun j : Fin k ↦ e j)
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) a <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b <;> intro hab
    · simp only [g, Fin.addCases_left] at hab
      exact congrArg (Fin.castAdd k) (equivCompl.injective (Subtype.ext hab))
    · simp only [g, Fin.addCases_left, Fin.addCases_right] at hab
      exact absurd ⟨j₂, hab.symm⟩ (equivCompl i₁).2
    · simp only [g, Fin.addCases_left, Fin.addCases_right] at hab
      exact absurd ⟨j₁, hab⟩ (equivCompl i₂).2
    · simp only [g, Fin.addCases_right] at hab
      exact congrArg (Fin.natAdd m) (e.injective hab)
  let σ : Equiv.Perm (Fin (m + k)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let A : Mat k m := Matrix.of fun i j ↦ N (σ (Fin.castAdd k i)) j
  refine ⟨σ, A, fun i j ↦ hN_le _ _, ?_⟩
  apply Subtype.ext
  have hNe : ∀ (s j : Fin k), N (σ (Fin.natAdd m s)) j = if s = j then (1 : ℝ) else 0 := by
    intro s j
    have hσs : σ (Fin.natAdd m s) = e s := by simp [σ, g]
    rw [hσs]
    change (Me * MeInv) s j = if s = j then (1 : ℝ) else 0
    rw [hMe_mul, Matrix.one_apply]
  have hcolN : ∀ y : E k,
      Matrix.toEuclideanLin (permOrth σ : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)
        (glueMK m k (y, Matrix.toEuclideanLin A y)) = Matrix.toEuclideanLin N y := by
    intro y
    ext idx
    obtain ⟨a, rfl⟩ := σ.surjective idx
    rw [toEuclideanLin_permOrth_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) a
    · simp only [glueMK, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.append_left]
      change Matrix.mulVec A y.ofLp i = Matrix.mulVec N y.ofLp (σ (Fin.castAdd k i))
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    · simp only [glueMK, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.append_right]
      change y.ofLp s = Matrix.mulVec N y.ofLp (σ (Fin.natAdd m s))
      simp only [Matrix.mulVec, dotProduct, hNe, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  have hM_mulVec : ∀ (v : Fin k → ℝ),
      Matrix.toEuclideanLin M (WithLp.toLp 2 v) = ∑ j : Fin k, v j • (b j : E (m + k)) := by
    intro v
    ext i
    change ∑ j : Fin k, M i j * v j = (∑ j : Fin k, v j • (b j : E (m + k))).ofLp i
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  ext x
  constructor
  · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
    change Matrix.toEuclideanLin (permOrth σ : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)
      (glueMK m k (y, Matrix.toEuclideanLin A y)) ∈ V.1
    rw [hcolN y]
    have hEq : Matrix.toEuclideanLin N y =
        Matrix.toEuclideanLin M (WithLp.toLp 2 (Matrix.mulVec MeInv y.ofLp)) := by
      ext i
      change Matrix.mulVec (M * MeInv) y.ofLp i = Matrix.mulVec M (Matrix.mulVec MeInv y.ofLp) i
      rw [Matrix.mulVec_mulVec]
    rw [hEq, hM_mulVec]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2
  · intro hx
    set c : Fin k → ℝ := fun j ↦ b.repr ⟨x, hx⟩ j
    set y : E k := WithLp.toLp 2 (Matrix.mulVec Me c)
    refine ⟨glueMK m k (y, Matrix.toEuclideanLin A y), ⟨y, rfl⟩, ?_⟩
    change Matrix.toEuclideanLin (permOrth σ : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)
      (glueMK m k (y, Matrix.toEuclideanLin A y)) = x
    rw [hcolN y]
    have hEq : Matrix.toEuclideanLin N y = Matrix.toEuclideanLin M (WithLp.toLp 2 c) := by
      ext i
      change Matrix.mulVec (M * MeInv) (Matrix.mulVec Me c) i = Matrix.mulVec M c i
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hInv_mul, Matrix.mul_one]
    rw [hEq, hM_mulVec]
    have h1 := b.sum_repr ⟨x, hx⟩
    simpa only [c, Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1

/-- The Grassmannian `G(m + k, k)` has Hausdorff dimension at most `m * k`. -/
theorem dimH_Gr_univ_le (m k : ℕ) :
    dimH (Set.univ : Set (Gr (m + k) k)) ≤ ENNReal.ofReal ((m * k : ℕ) : ℝ) := by
  rw [ENNReal.ofReal_natCast]
  have hcov : (Set.univ : Set (Gr (m + k) k)) ⊆
      ⋃ σ : Equiv.Perm (Fin (m + k)),
        (fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) '' matBox k m 1 := by
    intro V _
    obtain ⟨σ, A, hA, rfl⟩ := exists_perm_graphSubspace_of_Gr V
    exact Set.mem_iUnion.mpr ⟨σ, A, hA, rfl⟩
  calc dimH (Set.univ : Set (Gr (m + k) k))
      ≤ dimH (⋃ σ : Equiv.Perm (Fin (m + k)),
          (fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) '' matBox k m 1) :=
        dimH_mono hcov
    _ = ⨆ σ : Equiv.Perm (Fin (m + k)),
          dimH ((fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) '' matBox k m 1) :=
        dimH_iUnion _
    _ ≤ ((m * k : ℕ) : ℝ≥0∞) := by
        refine iSup_le fun σ ↦ ?_
        obtain ⟨K, hK⟩ := lipschitzOnWith_graphSubspace_matBox m k
        have hlip_chart : LipschitzOnWith (1 * K)
            (fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) (matBox k m 1) :=
          (lipschitzWith_rotate (permOrth σ)).comp_lipschitzOnWith hK
        let ψ : E (m * k) → Mat k m := fun x ↦
          Matrix.of fun i j ↦ 2 * x (finProdFinEquiv (i, j)) - 1
        have hψ_lip : LipschitzWith 2 ψ := by
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
          have hnn : (0 : ℝ) ≤ 2 * ‖x - y‖ := by positivity
          rw [Matrix.norm_le_iff hnn]
          intro i j
          change |2 * x (finProdFinEquiv (i, j)) - 1 - (2 * y (finProdFinEquiv (i, j)) - 1)| ≤
            2 * ‖x - y‖
          have hsub : 2 * x (finProdFinEquiv (i, j)) - 1 - (2 * y (finProdFinEquiv (i, j)) - 1) =
              2 * (x - y) (finProdFinEquiv (i, j)) := by
            simp [PiLp.sub_apply]; ring
          rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr
          exact PiLp.norm_apply_le (x - y) (finProdFinEquiv (i, j))
        let Q : Set (E (m * k)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
        have hψ_surj : matBox k m 1 ⊆ ψ '' Q := by
          intro A hA
          refine ⟨WithLp.toLp 2 fun idx ↦ (A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 + 1) / 2,
            fun idx ↦ ?_, ?_⟩
          · have h1 := abs_le.mp (hA (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
            exact ⟨by linarith, by linarith⟩
          · ext i j
            simp only [ψ, Matrix.of_apply, Equiv.symm_apply_apply]
            ring
        have hcomp : LipschitzOnWith ((1 * K) * 2)
            ((fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) ∘ ψ) (ψ ⁻¹' matBox k m 1) :=
          hlip_chart.comp (hψ_lip.lipschitzOnWith (s := ψ ⁻¹' matBox k m 1)) (Set.mapsTo_preimage _ _)
        have hQ_sub : Q ⊆ ψ ⁻¹' matBox k m 1 := by
          intro x hx i j
          have h1 := hx (finProdFinEquiv (i, j))
          change |2 * x (finProdFinEquiv (i, j)) - 1| ≤ 1
          rw [abs_le]
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hcompQ : LipschitzOnWith ((1 * K) * 2)
            ((fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) ∘ ψ) Q :=
          hcomp.mono hQ_sub
        calc dimH ((fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) '' matBox k m 1)
            ≤ dimH (((fun A : Mat k m ↦ rotate (permOrth σ) (graphSubspace A)) ∘ ψ) '' Q) := by
              refine dimH_mono ?_
              rw [Set.image_comp]
              exact Set.image_mono hψ_surj
          _ ≤ dimH Q := hcompQ.dimH_image_le
          _ = ((m * k : ℕ) : ℝ≥0∞) := MeasureTheory.dimH_euclideanUnitCube (m * k)

/-- Countable violation upgrade for a.e. theorems (Theorem 3.1 & Theorem 4.1, first part):
if `dimH (R V) ≤ max (m + τ) ((m + P) / 2)` fails on a set of positive Haar measure, then
`b < P` and there exist `s, d_0, d_plus` with `b < s < P < d_0 < d_plus < 2 s - m` such that
`¬ ∀ᵐ V, dimH (R V) ≤ ofReal s`. -/
theorem violation_upgrade_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {K : Set (E (m + k))} (hK : IsCompact K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    {R : Gr (m + k) k → Set (E (m + k))} (hRK : ∀ V, R V ⊆ K)
    (hfail : ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (R V) ≤ max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2)) :
    ∃ (s d_0 d_plus : ℝ),
      (m : ℝ) + τ < s ∧
      0 < s ∧ ENNReal.ofReal s < packingDim K ∧
      packingDim K < ENNReal.ofReal d_0 ∧
      d_0 < d_plus ∧ d_plus < 2 * s - (m : ℝ) ∧
      ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
        dimH (R V) ≤ ENNReal.ofReal s := by
  have hP_ne_top : packingDim K ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m + k)) (packingDim_le_finrank_E hK)
  set P : ℝ := (packingDim K).toReal
  have hP_eq : ENNReal.ofReal P = packingDim K := ENNReal.ofReal_toReal hP_ne_top
  set b : ℝ := max ((m : ℝ) + τ) (((m : ℝ) + P) / 2)
  have hb_eq : ENNReal.ofReal b =
      max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hP_nn : (0 : ℝ) ≤ P := ENNReal.toReal_nonneg
    rw [← hP_eq]
    have h2 : (((m : ℝ≥0∞) + ENNReal.ofReal P) / 2) = ENNReal.ofReal (((m : ℝ) + P) / 2) := by
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_add hm_nn hP_nn,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h2, ENNReal.ofReal_max]
  rw [← hb_eq] at hfail
  -- By countable union over n : ℕ, some s = b + 1/(n+1) still fails a.e.
  have hex : ∃ n : ℕ, ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (R V) ≤ ENNReal.ofReal (b + 1 / ((n : ℝ) + 1)) := by
    by_contra hall
    push Not at hall
    have hae : ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
        ∀ n : ℕ, dimH (R V) ≤ ENNReal.ofReal (b + 1 / ((n : ℝ) + 1)) :=
      ae_all_iff.mpr hall
    apply hfail
    filter_upwards [hae] with V hV
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (b + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal b)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend (Eventually.of_forall hV)
  obtain ⟨n, hn_fail⟩ := hex
  set s : ℝ := b + 1 / ((n : ℝ) + 1)
  have hbs : b < s := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hτs : (m : ℝ) + τ < s := lt_of_le_of_lt (le_max_left _ _) hbs
  have hs0 : 0 < s := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsP : ENNReal.ofReal s < packingDim K := by
    by_contra hge
    push Not at hge
    apply hn_fail
    refine Eventually.of_forall fun V ↦ ?_
    exact (dimH_mono (hRK V)).trans ((dimH_le_packingDim_E K).trans hge)
  have hsP_real : s < P := by
    rw [← hP_eq] at hsP
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hs0 (by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hlt.le) hsP))).mp hsP
  have h2s : P < 2 * s - (m : ℝ) := by
    have hbm : ((m : ℝ) + P) / 2 ≤ b := le_max_right _ _
    linarith
  let d_0 : ℝ := P + (2 * s - (m : ℝ) - P) / 3
  let d_plus : ℝ := P + 2 * (2 * s - (m : ℝ) - P) / 3
  refine ⟨s, d_0, d_plus, hτs, hs0, hsP, ?_, by dsimp [d_0, d_plus]; linarith,
    by dsimp [d_plus]; linarith, hn_fail⟩
  rw [← hP_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [d_0]; linarith)).mpr (by dsimp [d_0]; linarith)

/-- Countable violation upgrade for exceptional-direction theorems (Theorem 3.1 & Theorem 4.1,
second part): extracts a non-integer `0 < θ < k` and `b < s < P < d_0 < d_plus < 2 s - m - θ`. -/
theorem violation_upgrade_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {K : Set (E (m + k))} (hK : IsCompact K)
    {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    {R : Gr (m + k) k → Set (E (m + k))} (hRK : ∀ V, R V ⊆ K)
    (hfail : ¬ dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal))) :
    ∃ (θ s d_0 d_plus : ℝ),
      0 < θ ∧ θ < k ∧ (¬ ∃ z : ℤ, θ = (z : ℝ)) ∧
      b < s ∧ 0 < s ∧ ENNReal.ofReal s < packingDim K ∧
      packingDim K < ENNReal.ofReal d_0 ∧
      d_0 < d_plus ∧ d_plus < 2 * s - (m : ℝ) - θ ∧
      ENNReal.ofReal ((m * k : ℝ) - θ) <
        dimH {V : Gr (m + k) k | ENNReal.ofReal s < dimH (R V)} := by
  have hP_ne_top : packingDim K ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m + k)) (packingDim_le_finrank_E hK)
  set P : ℝ := (packingDim K).toReal
  have hP_eq : ENNReal.ofReal P = packingDim K := ENNReal.ofReal_toReal hP_ne_top
  have hP_le_n : P ≤ (m : ℝ) + (k : ℝ) := by
    have h1 : ENNReal.ofReal P ≤ ENNReal.ofReal ((m + k : ℕ) : ℝ) := by
      rw [hP_eq, ENNReal.ofReal_natCast]; exact packingDim_le_finrank_E hK
    have h2 : P ≤ ((m + k : ℕ) : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ ((m + k : ℕ) : ℝ) := Nat.cast_nonneg _
      exact (ENNReal.ofReal_le_ofReal_iff hm_nn).mp h1
    simpa [Nat.cast_add] using h2
  have hb0 : 0 < b := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbP_real : b < P := by
    rw [← hP_eq] at hbP
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hb0 (by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hlt.le) hbP))).mp hbP
  have h2b_pos : 0 < 2 * b - (m : ℝ) - P := by
    by_contra hle
    push Not at hle
    apply hfail
    rw [max_eq_left hle, sub_zero]
    have h1 : dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} ≤
        dimH (Set.univ : Set (Gr (m + k) k)) := dimH_mono (subset_univ _)
    exact h1.trans (by simpa [Nat.cast_mul] using dimH_Gr_univ_le m k)
  set θ₀ : ℝ := 2 * b - (m : ℝ) - P
  have hθ₀_lt_k : θ₀ < (k : ℝ) := by linarith
  have hfail' : ENNReal.ofReal ((m * k : ℝ) - θ₀) <
      dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} := by
    rw [max_eq_right h2b_pos.le] at hfail
    exact lt_of_not_ge hfail
  -- Pick non-integer θ ∈ (0, θ₀) with ofReal(mk - θ) < dimH E_b
  have hdim_gt : ∃ θ_hi : ℝ, 0 < θ_hi ∧ θ_hi < θ₀ ∧
      ENNReal.ofReal ((m * k : ℝ) - θ_hi) <
        dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} := by
    have hcont : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((m * k : ℝ) - t)) (𝓝[<] θ₀)
        (𝓝 (ENNReal.ofReal ((m * k : ℝ) - θ₀))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev1 : ∀ᶠ t in 𝓝[<] θ₀, ENNReal.ofReal ((m * k : ℝ) - t) <
        dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} :=
      hcont.eventually (gt_mem_nhds hfail')
    have hev2 : ∀ᶠ t in 𝓝[<] θ₀, t ∈ Set.Ioo (0 : ℝ) θ₀ := Ioo_mem_nhdsLT h2b_pos
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    exact ⟨t, ht2.1, ht2.2, ht1⟩
  obtain ⟨θ_hi, hθhi0, hθhi_lt, hθhi_dim⟩ := hdim_gt
  -- Perturb θ_hi slightly upward inside [θ_hi, θ₀) to avoid integers
  have hθ_exists : ∃ θ : ℝ, θ_hi ≤ θ ∧ θ < θ₀ ∧ ¬ ∃ z : ℤ, θ = (z : ℝ) := by
    by_cases h1 : ∃ z : ℤ, θ_hi = (z : ℝ)
    · rcases h1 with ⟨z, hz⟩
      set δ : ℝ := min ((θ₀ - θ_hi) / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ2 : δ < θ₀ - θ_hi := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨θ_hi + δ, by linarith, by linarith, ?_⟩
      rintro ⟨z', hz'⟩
      have hdiff : ((z' - z : ℤ) : ℝ) = δ := by push_cast; linarith
      have hgt : (0 : ℤ) < z' - z := by exact_mod_cast (hdiff.symm ▸ hδ0)
      have hlt : z' - z < (1 : ℤ) := by exact_mod_cast (hdiff.symm ▸ hδ1)
      omega
    · exact ⟨θ_hi, le_rfl, hθhi_lt, h1⟩
  obtain ⟨θ, hθ_ge, hθ_lt, hθ_nonint⟩ := hθ_exists
  have hθ0 : 0 < θ := lt_of_lt_of_le hθhi0 hθ_ge
  have hθk : θ < (k : ℝ) := lt_trans hθ_lt hθ₀_lt_k
  have hθ_dim : ENNReal.ofReal ((m * k : ℝ) - θ) <
      dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hθhi_dim
  -- By countable union over n : ℕ, some s = b + 1/(n+1) still has dimH > mk - θ
  have hunion : {V : Gr (m + k) k | ENNReal.ofReal b < dimH (R V)} =
      ⋃ n : ℕ, {V : Gr (m + k) k | ENNReal.ofReal (b + 1 / ((n : ℝ) + 1)) < dimH (R V)} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hV
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (b + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal b)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      exact (htend.eventually (gt_mem_nhds hV)).exists
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hn
  rw [hunion, dimH_iUnion, lt_iSup_iff] at hθ_dim
  obtain ⟨n, hn_dim⟩ := hθ_dim
  set s : ℝ := b + 1 / ((n : ℝ) + 1)
  have hbs : b < s := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hs0 : 0 < s := lt_trans hb0 hbs
  have hsP : ENNReal.ofReal s < packingDim K := by
    by_contra hge
    push Not at hge
    have hempty : {V : Gr (m + k) k | ENNReal.ofReal s < dimH (R V)} = ∅ := by
      ext V; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (dimH_mono (hRK V)).trans ((dimH_le_packingDim_E K).trans hge)
    rw [hempty, dimH_empty] at hn_dim
    exact not_lt_bot hn_dim
  have h2s : P < 2 * s - (m : ℝ) - θ := by
    dsimp only [θ₀] at hθ_lt
    linarith
  let d_0 : ℝ := P + (2 * s - (m : ℝ) - θ - P) / 3
  let d_plus : ℝ := P + 2 * (2 * s - (m : ℝ) - θ - P) / 3
  refine ⟨θ, s, d_0, d_plus, hθ0, hθk, hθ_nonint, hbs, hs0, hsP, ?_,
    by dsimp [d_0, d_plus]; linarith, by dsimp [d_plus]; linarith, hn_dim⟩
  rw [← hP_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [d_0]; linarith)).mpr (by dsimp [d_0]; linarith)

/-- Chart map `x ↦ Q (glueMK m k x)` sends `{x' ∈ K'' | PA A x' = PA A x}` into
`sectionAt K (rotate Q (graphSubspace A)).1 (Q (glueMK m k x))` when
`K'' = K' ∩ (Q ∘ glueMK)⁻¹ K`. -/
theorem chart_fiber_subset_sectionAt {m k : ℕ}
    (K : Set (E (m + k))) (K' : Set (Z k m))
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (A : Mat k m) (x : Z k m) :
    let Φ : Z k m → E (m + k) := fun w ↦
      Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k w)
    let K'' : Set (Z k m) := K' ∩ Φ ⁻¹' K
    Φ '' {x' ∈ K'' | PA A x' = PA A x} ⊆
      sectionAt K (rotate Q (graphSubspace A)).1 (Φ x) := by
  intro Φ K''
  rintro _ ⟨x', ⟨⟨_, hx'K⟩, hPA⟩, rfl⟩
  refine ⟨hx'K, ?_⟩
  refine ⟨Φ (x' - x), ?_, ?_⟩
  · -- Show Φ (x' - x) ∈ (rotate Q (graphSubspace A)).1
    refine ⟨glueMK m k (x' - x), ?_, rfl⟩
    refine ⟨x'.1 - x.1, ?_⟩
    have hdiff : x'.2 - x.2 = Matrix.toEuclideanLin A (x'.1 - x.1) := by
      have h0 : x'.2 - Matrix.toEuclideanLin A x'.1 = x.2 - Matrix.toEuclideanLin A x.1 := hPA
      rw [map_sub]
      ext i
      have hi := congrFun (congrArg WithLp.ofLp h0) i
      simp only [PiLp.sub_apply] at hi ⊢
      linarith
    dsimp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.id_apply]
    change glueMK m k (x'.1 - x.1, Matrix.toEuclideanLin A (x'.1 - x.1)) = glueMK m k (x' - x)
    congr 1
    exact Prod.ext rfl hdiff.symm
  · dsimp only [Φ]
    rw [map_sub, map_sub, add_sub_cancel]

/-! ### Smoothness and derivative identities for `dyadicBand` -/

private theorem contDiff_integral_of_bound {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {k m : ℕ} {R_s : ℝ} (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall 0 R_s)ᶜ = 0)
    (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {F : H → Z k m → W},
      (∀ x, ContDiff ℝ (n : WithTop ℕ∞) (F · x)) →
      (∀ (d : ℕ), d ≤ n → ∀ p : H, AEStronglyMeasurable (fun x ↦ iteratedFDeriv ℝ d (F · x) p) μ) →
      (∀ (d : ℕ), d ≤ n → ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Z k m) R_s,
        ∀ p ∈ Metric.closedBall (0 : H) R, ‖iteratedFDeriv ℝ d (F · x) p‖ ≤ C) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun p ↦ ∫ x, F p x ∂μ) := by
  induction n with
  | zero =>
    intro W _ _ _ F hcd hmeas hbd
    rw [Nat.cast_zero, contDiff_zero]
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨C, hC⟩ := hbd 0 le_rfl (‖p₀‖ + 1)
    have hsupp_ae : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Z k m) R_s :=
      ae_iff.mpr hsupp
    have hball_sub : Metric.ball p₀ 1 ⊆ Metric.closedBall (0 : H) (‖p₀‖ + 1) := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hp
      calc ‖p‖ = ‖(p - p₀) + p₀‖ := by abel_nf
        _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖p₀‖ := by linarith
        _ = ‖p₀‖ + 1 := add_comm _ _
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ ↦ max C 0) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun p ↦ ?_
      have hm := hmeas 0 le_rfl p
      have h0 : F p =
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ H) W ↦ f 0) ∘
            (fun x ↦ iteratedFDeriv ℝ 0 (F · x) p) := by
        funext x; simp [iteratedFDeriv_zero_apply]
      rw [h0]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ H) W 0).continuous).comp_aestronglyMeasurable hm
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦ ?_
      filter_upwards [hsupp_ae] with x hx
      have h1 := hC x hx p (hball_sub hp)
      rw [norm_iteratedFDeriv_zero] at h1
      exact h1.trans (le_max_left _ _)
    · exact Eventually.of_forall fun x ↦ (contDiff_zero.mp (hcd x)).continuousAt
  | succ n ih =>
    intro W _ _ _ F hcd hmeas hbd
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hsupp_ae : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Z k m) R_s :=
      ae_iff.mpr hsupp
    let F' : H → Z k m → (H →L[ℝ] W) := fun p x ↦ fderiv ℝ (F · x) p
    have hF_meas : ∀ p, AEStronglyMeasurable (F p) μ := fun p ↦ by
      have hm := hmeas 0 (Nat.zero_le _) p
      have h0 : F p = (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ H) W ↦ f 0) ∘
          (fun x ↦ iteratedFDeriv ℝ 0 (F · x) p) := by
        funext x; simp [iteratedFDeriv_zero_apply]
      rw [h0]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ H) W 0).continuous).comp_aestronglyMeasurable hm
    have hF'_meas : ∀ p, AEStronglyMeasurable (F' p) μ := fun p ↦ by
      have hm := hmeas 1 (Nat.succ_le_succ (Nat.zero_le n)) p
      have h1 : F' p = (continuousMultilinearCurryFin1 ℝ H W) ∘
          (fun x ↦ iteratedFDeriv ℝ 1 (F · x) p) := by
        funext x
        ext v
        simp [F', iteratedFDeriv_one_apply]
      rw [h1]
      exact (continuousMultilinearCurryFin1 ℝ H W).continuous.comp_aestronglyMeasurable hm
    have hhas : ∀ p₀ : H, HasFDerivAt (fun p ↦ ∫ x, F p x ∂μ) (∫ x, F' p₀ x ∂μ) p₀ := by
      intro p₀
      obtain ⟨C₀, hC₀⟩ := hbd 0 (Nat.zero_le _) ‖p₀‖
      obtain ⟨C₁, hC₁⟩ := hbd 1 (Nat.succ_le_succ (Nat.zero_le n)) (‖p₀‖ + 1)
      have hball_sub : Metric.ball p₀ 1 ⊆ Metric.closedBall (0 : H) (‖p₀‖ + 1) := by
        intro p hp
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hp
        calc ‖p‖ = ‖(p - p₀) + p₀‖ := by abel_nf
          _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖p₀‖ := by linarith
          _ = ‖p₀‖ + 1 := add_comm _ _
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ zero_lt_one)
        (Eventually.of_forall hF_meas) ?_ (hF'_meas p₀) ?_ (integrable_const (max C₁ 0)) ?_
      · refine Integrable.mono' (integrable_const (max C₀ 0)) (hF_meas p₀) ?_
        filter_upwards [hsupp_ae] with x hx
        have h1 := hC₀ x hx p₀ (by simp [Metric.mem_closedBall])
        rw [norm_iteratedFDeriv_zero] at h1
        exact h1.trans (le_max_left _ _)
      · filter_upwards [hsupp_ae] with x hx p hp
        have h1 := hC₁ x hx p (hball_sub hp)
        rw [norm_iteratedFDeriv_one] at h1
        exact h1.trans (le_max_left _ _)
      · exact Eventually.of_forall fun x p _ ↦
          ((hcd x).differentiable (by simp) p).hasFDerivAt
    refine ⟨fun p ↦ (hhas p).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
    have hfd_eq : fderiv ℝ (fun p ↦ ∫ x, F p x ∂μ) = fun p ↦ ∫ x, F' p x ∂μ := by
      funext p; exact (hhas p).fderiv
    rw [hfd_eq]
    refine ih (W := H →L[ℝ] W) (F := F') ?_ ?_ ?_
    · intro x
      have hx := hcd x
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hx
      exact hx.2.2
    · intro d hd p
      have hm := hmeas (d + 1) (Nat.succ_le_succ hd) p
      have heq : (fun x ↦ iteratedFDeriv ℝ d (F' · x) p) =
          (continuousMultilinearCurryRightEquiv' ℝ d H W) ∘
            (fun x ↦ iteratedFDeriv ℝ (d + 1) (F · x) p) := by
        funext x
        have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := (F · x)) (x := p) (n := d)
        simp only [Function.comp_apply]
        rw [h1]
        exact ((continuousMultilinearCurryRightEquiv' ℝ d H W).apply_symm_apply _).symm
      rw [heq]
      exact (continuousMultilinearCurryRightEquiv' ℝ d H W).continuous.comp_aestronglyMeasurable hm
    · intro d hd R
      obtain ⟨C, hC⟩ := hbd (d + 1) (Nat.succ_le_succ hd) R
      refine ⟨C, fun x hx p hp ↦ ?_⟩
      simpa only [F', norm_iteratedFDeriv_fderiv] using hC x hx p hp

private def evalMatCLM {k m : ℕ} (x : Z k m) : Mat k m →L[ℝ] E m :=
  ((LinearMap.flip (Matrix.toEuclideanLin (m := Fin m) (n := Fin k) (𝕜 := ℝ)).toLinearMap) x.1).toContinuousLinearMap

private def affineArgCLM {k m : ℕ} (x : Z k m) : (Mat k m × E m) →L[ℝ] E m :=
  ContinuousLinearMap.snd ℝ (Mat k m) (E m) +
    (evalMatCLM x).comp (ContinuousLinearMap.fst ℝ (Mat k m) (E m))

private theorem affineArgCLM_apply {k m : ℕ} (x : Z k m) (p : Mat k m × E m) :
    affineArgCLM x p - x.2 = p.2 - PA p.1 x := by
  change (p.2 + Matrix.toEuclideanLin p.1 x.1) - x.2 = p.2 - (x.2 - Matrix.toEuclideanLin p.1 x.1)
  abel

private theorem norm_affineArgCLM_le {k m : ℕ} (x : Z k m) :
    ‖affineArgCLM x‖ ≤ 1 + (Real.sqrt (m : ℝ) * (k : ℝ)) * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  have h1 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have h2 : ‖Matrix.toEuclideanLin p.1 x.1‖ ≤ Real.sqrt (m : ℝ) * (k : ℝ) * ‖p.1‖ * ‖x.1‖ := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin m, ‖(Matrix.toEuclideanLin p.1 x.1) i‖ ≤ (k : ℝ) * ‖p.1‖ * ‖x.1‖ := by
      intro i
      change |∑ c : Fin k, p.1 i c * x.1 c| ≤ (k : ℝ) * ‖p.1‖ * ‖x.1‖
      calc |∑ c : Fin k, p.1 i c * x.1 c|
          ≤ ∑ c : Fin k, |p.1 i c * x.1 c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin k, |p.1 i c| * |x.1 c| := by simp only [abs_mul]
        _ ≤ ∑ _c : Fin k, ‖p.1‖ * ‖x.1‖ := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hp : |p.1 i c| ≤ ‖p.1‖ := (norm_le_pi_norm (p.1 i) c).trans (norm_le_pi_norm p.1 i)
            have hx : |x.1 c| ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 c
            exact mul_le_mul hp hx (abs_nonneg _) (norm_nonneg _)
        _ = (k : ℝ) * ‖p.1‖ * ‖x.1‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin p.1 x.1) i‖ ^ 2 ≤
        (m : ℝ) * ((k : ℝ) * ‖p.1‖ * ‖x.1‖) ^ 2 := by
      calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin p.1 x.1) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((k : ℝ) * ‖p.1‖ * ‖x.1‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact sq_le_sq' (by linarith [norm_nonneg ((Matrix.toEuclideanLin p.1 x.1) i),
              show (0 : ℝ) ≤ (k : ℝ) * ‖p.1‖ * ‖x.1‖ by positivity]) (hcoord i)
        _ = (m : ℝ) * ((k : ℝ) * ‖p.1‖ * ‖x.1‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc Real.sqrt (∑ i : Fin m, ‖(Matrix.toEuclideanLin p.1 x.1) i‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * ((k : ℝ) * ‖p.1‖ * ‖x.1‖) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (m : ℝ) * ((k : ℝ) * ‖p.1‖ * ‖x.1‖) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (m : ℝ) * (k : ℝ) * ‖p.1‖ * ‖x.1‖ := by ring
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  change ‖p.2 + Matrix.toEuclideanLin p.1 x.1‖ ≤ _
  calc ‖p.2 + Matrix.toEuclideanLin p.1 x.1‖
      ≤ ‖p.2‖ + ‖Matrix.toEuclideanLin p.1 x.1‖ := norm_add_le _ _
    _ ≤ ‖p‖ + Real.sqrt (m : ℝ) * (k : ℝ) * ‖p.1‖ * ‖x.1‖ := by linarith
    _ ≤ ‖p‖ + Real.sqrt (m : ℝ) * (k : ℝ) * ‖p‖ * ‖x‖ := by
        have hnn : 0 ≤ Real.sqrt (m : ℝ) * (k : ℝ) := by positivity
        gcongr
    _ = (1 + Real.sqrt (m : ℝ) * (k : ℝ) * ‖x‖) * ‖p‖ := by ring

private def matEquivE (k m : ℕ) : E (m * k) ≃L[ℝ] Mat k m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      invFun := fun A ↦ WithLp.toLp 2 fun idx ↦ A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      map_add' := fun u v ↦ by ext i j; simp
      map_smul' := fun c u ↦ by ext i j; simp
      left_inv := fun v ↦ by
        ext idx
        simp only [Matrix.of_apply, WithLp.ofLp_toLp, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun A ↦ by ext i j; simp }

private def prodMatEquiv (k m : ℕ) : (E (m * k) × E m) ≃L[ℝ] (Mat k m × E m) :=
  (matEquivE k m).prodCongr (ContinuousLinearEquiv.refl ℝ (E m))

private def affineArgE {k m : ℕ} (x : Z k m) : (E (m * k) × E m) →L[ℝ] E m :=
  (affineArgCLM x).comp (prodMatEquiv k m).toContinuousLinearMap

private theorem affineArgE_apply {k m : ℕ} (x : Z k m) (q : E (m * k) × E m) :
    affineArgE x q - x.2 = q.2 - PA (matEquivE k m q.1) x :=
  affineArgCLM_apply x (prodMatEquiv k m q)

private theorem norm_affineArgE_le {k m : ℕ} (x : Z k m) :
    ‖affineArgE x‖ ≤ 1 + (Real.sqrt (m : ℝ) * (k : ℝ)) * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  have h1 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have h2 : ‖Matrix.toEuclideanLin (matEquivE k m q.1) x.1‖ ≤
      Real.sqrt (m : ℝ) * (k : ℝ) * ‖q.1‖ * ‖x.1‖ := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin m,
        ‖(Matrix.toEuclideanLin (matEquivE k m q.1) x.1) i‖ ≤ (k : ℝ) * ‖q.1‖ * ‖x.1‖ := by
      intro i
      change |∑ c : Fin k, q.1 (finProdFinEquiv (i, c)) * x.1 c| ≤ (k : ℝ) * ‖q.1‖ * ‖x.1‖
      calc |∑ c : Fin k, q.1 (finProdFinEquiv (i, c)) * x.1 c|
          ≤ ∑ c : Fin k, |q.1 (finProdFinEquiv (i, c)) * x.1 c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin k, |q.1 (finProdFinEquiv (i, c))| * |x.1 c| := by simp only [abs_mul]
        _ ≤ ∑ _c : Fin k, ‖q.1‖ * ‖x.1‖ := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact mul_le_mul (PiLp.norm_apply_le q.1 (finProdFinEquiv (i, c)))
              (PiLp.norm_apply_le x.1 c) (abs_nonneg _) (norm_nonneg _)
        _ = (k : ℝ) * ‖q.1‖ * ‖x.1‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin (matEquivE k m q.1) x.1) i‖ ^ 2 ≤
        (m : ℝ) * ((k : ℝ) * ‖q.1‖ * ‖x.1‖) ^ 2 := by
      calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin (matEquivE k m q.1) x.1) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((k : ℝ) * ‖q.1‖ * ‖x.1‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact sq_le_sq' (by linarith [norm_nonneg ((Matrix.toEuclideanLin (matEquivE k m q.1) x.1) i),
              show (0 : ℝ) ≤ (k : ℝ) * ‖q.1‖ * ‖x.1‖ by positivity]) (hcoord i)
        _ = (m : ℝ) * ((k : ℝ) * ‖q.1‖ * ‖x.1‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc Real.sqrt (∑ i : Fin m, ‖(Matrix.toEuclideanLin (matEquivE k m q.1) x.1) i‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * ((k : ℝ) * ‖q.1‖ * ‖x.1‖) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (m : ℝ) * ((k : ℝ) * ‖q.1‖ * ‖x.1‖) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (m : ℝ) * (k : ℝ) * ‖q.1‖ * ‖x.1‖ := by ring
  have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  change ‖q.2 + Matrix.toEuclideanLin (matEquivE k m q.1) x.1‖ ≤ _
  calc ‖q.2 + Matrix.toEuclideanLin (matEquivE k m q.1) x.1‖
      ≤ ‖q.2‖ + ‖Matrix.toEuclideanLin (matEquivE k m q.1) x.1‖ := norm_add_le _ _
    _ ≤ ‖q‖ + Real.sqrt (m : ℝ) * (k : ℝ) * ‖q.1‖ * ‖x.1‖ := by linarith
    _ ≤ ‖q‖ + Real.sqrt (m : ℝ) * (k : ℝ) * ‖q‖ * ‖x‖ := by
        have hnn : 0 ≤ Real.sqrt (m : ℝ) * (k : ℝ) := by positivity
        gcongr
    _ = (1 + Real.sqrt (m : ℝ) * (k : ℝ) * ‖x‖) * ‖q‖ := by ring

private theorem continuous_compCLM_of_finDim {X H : Type} [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {m d : ℕ}
    {f : X → ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ E m) ℝ} (hf : Continuous f)
    {L : X → (H →L[ℝ] E m)} (hL : Continuous L) :
    Continuous (fun x : X ↦ (f x).compContinuousLinearMap (fun _ ↦ L x)) := by
  let bH := Module.finBasis ℝ H
  let N := Module.finrank ℝ H
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ H) ℝ →ₗ[ℝ] ((Fin d → Fin N) → ℝ) :=
    { toFun := fun M idx ↦ M (fun i ↦ bH (idx i))
      map_add' := fun M₁ M₂ ↦ by ext idx; simp
      map_smul' := fun c M ↦ by ext idx; simp }
  have hΦ_inj : Function.Injective Φ := by
    intro M₁ M₂ hM
    ext v
    have hv : ∀ i : Fin d, v i = ∑ r : Fin N, bH.repr (v i) r • bH r := fun i ↦
      (bH.sum_repr (v i)).symm
    have hM_eq : ∀ (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ H) ℝ),
        M v = ∑ idx : Fin d → Fin N, (∏ i : Fin d, bH.repr (v i) (idx i)) * M (fun i ↦ bH (idx i)) := by
      intro M
      change M.toMultilinearMap v = _
      conv_lhs => rw [show v = fun i ↦ ∑ r ∈ Finset.univ, bH.repr (v i) r • bH r from funext hv]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simpa [smul_eq_mul] using M.map_smul_univ (fun i ↦ bH.repr (v i) (idx i)) (fun i ↦ bH (idx i))
    rw [hM_eq M₁, hM_eq M₂]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    exact congrArg (fun t ↦ (∏ i : Fin d, bH.repr (v i) (idx i)) * t) (congrFun hM idx)
  let eΦ := LinearEquiv.ofInjective Φ hΦ_inj
  have heΦ_symm_cont : Continuous eΦ.symm := eΦ.symm.toLinearMap.continuous_of_finiteDimensional
  have hcoord_cont : ∀ idx : Fin d → Fin N,
      Continuous (fun x : X ↦ Φ ((f x).compContinuousLinearMap (fun _ ↦ L x)) idx) := by
    intro idx
    have hexp : (fun x : X ↦ Φ ((f x).compContinuousLinearMap (fun _ ↦ L x)) idx) =
        fun x ↦ ∑ jdx : Fin d → Fin m,
          (∏ i : Fin d, (L x (bH (idx i))) (jdx i)) *
            f x (fun i ↦ EuclideanSpace.single (jdx i) (1 : ℝ)) := by
      funext x
      change (f x).toMultilinearMap (fun i ↦ L x (bH (idx i))) = _
      have hv : ∀ i : Fin d, L x (bH (idx i)) =
          ∑ r ∈ Finset.univ, (L x (bH (idx i))) r • EuclideanSpace.single r (1 : ℝ) := fun i ↦ by
        ext a
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
          PiLp.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ a) h
      conv_lhs => rw [show (fun i ↦ L x (bH (idx i))) =
        fun i ↦ ∑ r ∈ Finset.univ, (L x (bH (idx i))) r • EuclideanSpace.single r (1 : ℝ) from funext hv]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun jdx _ ↦ ?_
      simpa [smul_eq_mul] using (f x).map_smul_univ
        (fun i ↦ (L x (bH (idx i))) (jdx i)) (fun i ↦ EuclideanSpace.single (jdx i) (1 : ℝ))
    rw [hexp]
    refine continuous_finsetSum _ fun jdx _ ↦ ?_
    refine Continuous.mul (continuous_finsetProd _ fun i _ ↦ ?_) ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (jdx i)).continuous).comp
        (((ContinuousLinearMap.apply ℝ (E m) (bH (idx i))).continuous).comp hL)
    · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d ↦ E m) ℝ
        (fun i ↦ EuclideanSpace.single (jdx i) (1 : ℝ))).continuous).comp hf
  have hrange_cont : Continuous (fun x : X ↦
      (⟨Φ ((f x).compContinuousLinearMap (fun _ ↦ L x)), ⟨_, rfl⟩⟩ : LinearMap.range Φ)) :=
    Continuous.subtype_mk (continuous_pi hcoord_cont) _
  have heq : (fun x : X ↦ (f x).compContinuousLinearMap (fun _ ↦ L x)) =
      fun x ↦ eΦ.symm ⟨Φ ((f x).compContinuousLinearMap (fun _ ↦ L x)), ⟨_, rfl⟩⟩ := by
    funext x
    exact (eΦ.symm_apply_apply _).symm
  rw [heq]
  exact heΦ_symm_cont.comp hrange_cont

/-- `dyadicBand part j μ φ` is `C^∞` for finite compactly supported `μ` and bounded measurable `φ`. -/
theorem contDiff_dyadicBand {k m : ℕ} (part : RadialDyadicPartition m) (j : ℕ)
    {R_s : ℝ} (hR : 0 < R_s) (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall 0 R_s)ᶜ = 0)
    {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (dyadicBand part j μ φ) := by
  obtain ⟨M, hM⟩ := hφb
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  suffices hE : ContDiff ℝ (⊤ : ℕ∞) (dyadicBand part j μ φ ∘ prodMatEquiv k m) by
    have hcomp := hE.comp (prodMatEquiv k m).symm.contDiff
    convert hcomp using 1
    funext p
    exact congrArg (dyadicBand part j μ φ) ((prodMatEquiv k m).apply_symm_apply p).symm
  refine contDiff_infty.mpr fun n ↦ ?_
  let F : (E (m * k) × E m) → Z k m → ℝ := fun q x ↦
    φ x.1 * part.kernel j (q.2 - PA (matEquivE k m q.1) x)
  have hiter_eq : ∀ (d : ℕ) (x : Z k m) (q : E (m * k) × E m),
      iteratedFDeriv ℝ d (F · x) q =
        φ x.1 • ((iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)).compContinuousLinearMap
          (fun _ ↦ affineArgE x)) := by
    intro d x q
    have hF_eq : (fun r ↦ F r x) = φ x.1 • (fun r ↦ (part.kernel j) ((affineArgE x) r - x.2)) := by
      funext r
      simp only [F, Pi.smul_apply, smul_eq_mul, affineArgE_apply]
    have hcd_inner : ContDiff ℝ (d : WithTop ℕ∞) (fun r ↦ part.kernel j ((affineArgE x) r - x.2)) :=
      ((part.smooth j).of_le (by simp)).comp ((affineArgE x).contDiff.sub contDiff_const)
    rw [hF_eq, iteratedFDeriv_const_smul_apply hcd_inner.contDiffAt]
    congr 1
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (affineArgE x)
      (f := fun v ↦ part.kernel j (v - x.2))
      (((part.smooth j).of_le (by simp)).comp (contDiff_id.sub contDiff_const))
      (i := d) (x := q) le_rfl
    have htrans : iteratedFDeriv ℝ d (fun v ↦ part.kernel j (v - x.2)) (affineArgE x q) =
        iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x) := by
      rw [← affineArgE_apply]
      simpa [sub_eq_add_neg] using
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := part.kernel j) (n := d) (a := -x.2) (affineArgE x q)
    change iteratedFDeriv ℝ d ((fun v ↦ part.kernel j (v - x.2)) ∘ ⇑(affineArgE x)) q = _
    rw [hcomp, htrans]
  have heq_band : (dyadicBand part j μ φ ∘ prodMatEquiv k m) = fun q ↦ ∫ x, F q x ∂μ := by
    funext q; rfl
  rw [heq_band]
  refine contDiff_integral_of_bound (R_s := R_s) μ hsupp n (F := F) ?_ ?_ ?_
  · intro x
    have hsub : ContDiff ℝ (n : WithTop ℕ∞) (fun q : E (m * k) × E m ↦ q.2 - PA (matEquivE k m q.1) x) := by
      have : (fun q : E (m * k) × E m ↦ q.2 - PA (matEquivE k m q.1) x) = fun q ↦ affineArgE x q - x.2 := by
        funext q; exact (affineArgE_apply x q).symm
      rw [this]
      exact (affineArgE x).contDiff.sub contDiff_const
    exact contDiff_const.mul (((part.smooth j).of_le (by simp)).comp hsub)
  · intro d _ q
    have heq : (fun x : Z k m ↦ iteratedFDeriv ℝ d (F · x) q) = fun x ↦
        φ x.1 • ((iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)).compContinuousLinearMap
          (fun _ ↦ affineArgE x)) := by
      funext x; exact hiter_eq d x q
    rw [heq]
    have h1 : AEStronglyMeasurable (fun x : Z k m ↦ φ x.1) μ :=
      (hφm.comp measurable_fst).aestronglyMeasurable
    have h2 : Continuous (fun x : Z k m ↦ iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)) :=
      ((part.smooth j).continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id)))
    have h3 : Continuous (fun x : Z k m ↦ affineArgE x) := by
      let T : E k →ₗ[ℝ] ((E (m * k) × E m) →L[ℝ] E m) :=
        { toFun := fun y ↦
            ((LinearMap.flip (Matrix.toEuclideanLin (m := Fin m) (n := Fin k) (𝕜 := ℝ)).toLinearMap) y).toContinuousLinearMap.comp
              ((matEquivE k m).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (E (m * k)) (E m)))
          map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun p ↦ by simp [map_add]
          map_smul' := fun c y ↦ ContinuousLinearMap.ext fun p ↦ by simp [map_smul] }
      have hT : Continuous (fun x : Z k m ↦ T x.1) :=
        T.continuous_of_finiteDimensional.comp continuous_fst
      have haff : (fun x : Z k m ↦ affineArgE x) =
          fun x ↦ ContinuousLinearMap.snd ℝ (E (m * k)) (E m) + T x.1 := by
        funext x
        exact ContinuousLinearMap.ext fun p ↦ rfl
      rw [haff]
      exact continuous_const.add hT
    have hcomp_cont : Continuous (fun x : Z k m ↦
        (iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)).compContinuousLinearMap
          (fun _ ↦ affineArgE x)) :=
      continuous_compCLM_of_finDim h2 h3
    exact h1.smul hcomp_cont.aestronglyMeasurable
  · intro d _ _R
    obtain ⟨C, _, hC⟩ := part.decay d 0
    let K : ℝ := C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((m : ℝ)) - (d : ℝ))
    refine ⟨max M 0 * (K * (1 + Real.sqrt (m : ℝ) * (k : ℝ) * R_s) ^ d), fun x hx q _ ↦ ?_⟩
    rw [hiter_eq d x q, norm_smul, Real.norm_eq_abs]
    have hker : ‖iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)‖ ≤ K := by
      have h1 := hC j (q.2 - PA (matEquivE k m q.1) x)
      simpa [K] using h1
    have hcomp_norm : ‖(iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)).compContinuousLinearMap
        (fun _ ↦ affineArgE x)‖ ≤
        ‖iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)‖ * ∏ _i : Fin d, ‖affineArgE x‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    have hx_norm : ‖x‖ ≤ R_s := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hL : ‖affineArgE x‖ ≤ 1 + Real.sqrt (m : ℝ) * (k : ℝ) * R_s :=
      (norm_affineArgE_le x).trans (by gcongr)
    have hprod : ∏ _i : Fin d, ‖affineArgE x‖ ≤ (1 + Real.sqrt (m : ℝ) * (k : ℝ) * R_s) ^ d := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hL d
    have hφx : |φ x.1| ≤ max M 0 := (hM x.1).trans (le_max_left _ _)
    calc |φ x.1| * ‖(iteratedFDeriv ℝ d (part.kernel j) (q.2 - PA (matEquivE k m q.1) x)).compContinuousLinearMap
            (fun _ ↦ affineArgE x)‖
        ≤ max M 0 * (K * (1 + Real.sqrt (m : ℝ) * (k : ℝ) * R_s) ^ d) := by
          refine mul_le_mul hφx ?_ (norm_nonneg _) hM0
          exact hcomp_norm.trans (mul_le_mul hker hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity))

private def iterPartialKer {m : ℕ} : OutputMultiIndex m → (E m → ℝ) → E m → ℝ
  | [], f => f
  | coord :: rest, f => fun v ↦
      fderiv ℝ (iterPartialKer rest f) v (EuclideanSpace.single coord (1 : ℝ))

private theorem contDiff_and_bound_iterPartialKer {m : ℕ} (part : RadialDyadicPartition m) (j : ℕ)
    (b : OutputMultiIndex m) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPartialKer b (part.kernel j)) ∧
      ∀ d : ℕ, ∃ C : ℝ, ∀ v : E m, ‖iteratedFDeriv ℝ d (iterPartialKer b (part.kernel j)) v‖ ≤ C := by
  induction b with
  | nil =>
    refine ⟨part.smooth j, fun d ↦ ?_⟩
    obtain ⟨C, _, hC⟩ := part.decay d 0
    refine ⟨C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((m : ℝ)) - (d : ℝ)), fun v ↦ ?_⟩
    change ‖iteratedFDeriv ℝ d (part.kernel j) v‖ ≤ _
    simpa using hC j v
  | cons coord rest ih =>
    rcases ih with ⟨hcd, hbd⟩
    let ev : (E m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single coord (1 : ℝ))
    have heq : iterPartialKer (coord :: rest) (part.kernel j) =
        fun v ↦ ev (fderiv ℝ (iterPartialKer rest (part.kernel j)) v) := rfl
    have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (iterPartialKer rest (part.kernel j))) :=
      hcd.fderiv_right (by simp)
    have hcd' : ContDiff ℝ (⊤ : ℕ∞) (iterPartialKer (coord :: rest) (part.kernel j)) := by
      rw [heq]
      exact ev.contDiff.comp hfd_cd
    refine ⟨hcd', fun d ↦ ?_⟩
    obtain ⟨C, hC⟩ := hbd (d + 1)
    refine ⟨‖ev‖ * max C 0, fun v ↦ ?_⟩
    rw [heq]
    have h1 := ev.norm_iteratedFDeriv_comp_left (f := fderiv ℝ (iterPartialKer rest (part.kernel j)))
      (n := d) (x := v) (hfd_cd.of_le (by simp : (d : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((hC v).trans (le_max_left _ _)) (norm_nonneg _))

private theorem iterPartialU_dyadicBand_eq {k m : ℕ} (part : RadialDyadicPartition m) (j : ℕ)
    {R_s : ℝ} (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall 0 R_s)ᶜ = 0)
    (b : OutputMultiIndex m) {φ : E k → ℝ} (hφm : Measurable φ)
    (hφb : ∃ M, ∀ x ∈ Metric.closedBall (0 : Z k m) R_s, |φ x.1| ≤ M)
    (p : Mat k m × E m) :
    iterPartialU b (dyadicBand part j μ φ) p =
      ∫ x : Z k m, φ x.1 * iterPartialKer b (part.kernel j) (p.2 - PA p.1 x) ∂μ := by
  induction b generalizing p with
  | nil => rfl
  | cons coord rest ih =>
    obtain ⟨M, hM⟩ := hφb
    have hsupp_ae : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Z k m) R_s :=
      ae_iff.mpr hsupp
    rcases contDiff_and_bound_iterPartialKer part j rest with ⟨hcd_g, hbd_g⟩
    obtain ⟨C₀, hC₀⟩ := hbd_g 0
    obtain ⟨C₁, hC₁⟩ := hbd_g 1
    set g : E m → ℝ := iterPartialKer rest (part.kernel j)
    have hfun_eq : (fun u : E m ↦ iterPartialU rest (dyadicBand part j μ φ) (p.1, u)) =
        fun u ↦ ∫ x : Z k m, φ x.1 * g (u - PA p.1 x) ∂μ := by
      funext u; exact ih (p.1, u)
    have hF_meas : ∀ u : E m, AEStronglyMeasurable (fun x : Z k m ↦ φ x.1 * g (u - PA p.1 x)) μ := by
      intro u
      have h1 : Measurable (fun x : Z k m ↦ φ x.1) := hφm.comp measurable_fst
      have h2 : Continuous (fun x : Z k m ↦ g (u - PA p.1 x)) :=
        hcd_g.continuous.comp (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id)))
      exact (h1.mul h2.measurable).aestronglyMeasurable
    let F' : E m → Z k m → (E m →L[ℝ] ℝ) := fun u x ↦ φ x.1 • fderiv ℝ g (u - PA p.1 x)
    have hF'_meas : AEStronglyMeasurable (F' p.2) μ := by
      have h1 : Measurable (fun x : Z k m ↦ φ x.1) := hφm.comp measurable_fst
      have h2 : Continuous (fun x : Z k m ↦ fderiv ℝ g (p.2 - PA p.1 x)) :=
        (hcd_g.continuous_fderiv (by simp)).comp
          (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id)))
      exact (h1.smul h2.measurable).aestronglyMeasurable
    have hhas : HasFDerivAt (fun u : E m ↦ ∫ x : Z k m, φ x.1 * g (u - PA p.1 x) ∂μ)
        (∫ x : Z k m, F' p.2 x ∂μ) p.2 := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p.2 zero_lt_one)
        (Eventually.of_forall hF_meas) ?_ hF'_meas ?_
        (integrable_const (max M 0 * max C₁ 0)) ?_
      · refine Integrable.mono' (integrable_const (max M 0 * max C₀ 0)) (hF_meas p.2) ?_
        filter_upwards [hsupp_ae] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hC₀ (p.2 - PA p.1 x)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        exact mul_le_mul ((hM x hx).trans (le_max_left _ _)) (h1.trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)
      · filter_upwards [hsupp_ae] with x hx u _
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := hC₁ (u - PA p.1 x)
        rw [norm_iteratedFDeriv_one] at h1
        exact mul_le_mul ((hM x hx).trans (le_max_left _ _)) (h1.trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      · refine Eventually.of_forall fun x u _ ↦ ?_
        have hsub : HasFDerivAt (fun v : E m ↦ v - PA p.1 x) (ContinuousLinearMap.id ℝ (E m)) u :=
          (hasFDerivAt_id u).sub_const _
        have hg' : HasFDerivAt g (fderiv ℝ g (u - PA p.1 x)) (u - PA p.1 x) :=
          (hcd_g.differentiable (by simp) _).hasFDerivAt
        have hcomp := (hg'.comp u hsub).const_mul (φ x.1)
        simpa [F'] using hcomp
    have hF'_int : Integrable (F' p.2) μ := by
      refine Integrable.mono' (integrable_const (max M 0 * max C₁ 0)) hF'_meas ?_
      filter_upwards [hsupp_ae] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hC₁ (p.2 - PA p.1 x)
      rw [norm_iteratedFDeriv_one] at h1
      exact mul_le_mul ((hM x hx).trans (le_max_left _ _)) (h1.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    change fderiv ℝ (fun u : E m ↦ iterPartialU rest (dyadicBand part j μ φ) (p.1, u)) p.2
      (EuclideanSpace.single coord (1 : ℝ)) = _
    rw [hfun_eq, hhas.fderiv, ContinuousLinearMap.integral_apply hF'_int]
    rfl

private theorem contDiff_iterPartialU {k m : ℕ} (b : OutputMultiIndex m)
    {f : Mat k m × E m → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPartialU b f) := by
  suffices hE : ContDiff ℝ (⊤ : ℕ∞) (iterPartialU b f ∘ prodMatEquiv k m) by
    have hcomp := hE.comp (prodMatEquiv k m).symm.contDiff
    convert hcomp using 1
    funext p
    exact congrArg (iterPartialU b f) ((prodMatEquiv k m).apply_symm_apply p).symm
  induction b with
  | nil => exact hf.comp (prodMatEquiv k m).contDiff
  | cons coord rest ih =>
    letI : ContinuousSMul ℝ (E (m * k) × E m) :=
      ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
    let v : E (m * k) × E m := (0, EuclideanSpace.single coord (1 : ℝ))
    have heq : iterPartialU (coord :: rest) f ∘ prodMatEquiv k m =
        fun q ↦ fderiv ℝ (iterPartialU rest f ∘ prodMatEquiv k m) q v := by
      funext q
      change fderiv ℝ (fun u : E m ↦ iterPartialU rest f (matEquivE k m q.1, u)) q.2
        (EuclideanSpace.single coord (1 : ℝ)) = _
      have hcomp : HasFDerivAt (fun u : E m ↦ iterPartialU rest f (matEquivE k m q.1, u))
          ((fderiv ℝ (iterPartialU rest f ∘ prodMatEquiv k m) q).comp
            (ContinuousLinearMap.inr ℝ (E (m * k)) (E m))) q.2 := by
        have h1 : HasFDerivAt (iterPartialU rest f ∘ prodMatEquiv k m)
            (fderiv ℝ (iterPartialU rest f ∘ prodMatEquiv k m) q) q :=
          (ih.differentiable (by simp) q).hasFDerivAt
        have h2 : HasFDerivAt (fun u : E m ↦ (q.1, u))
            (ContinuousLinearMap.inr ℝ (E (m * k)) (E m)) q.2 :=
          (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
        exact h1.comp q.2 h2
      rw [hcomp.fderiv]
      rfl
    rw [heq]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- Key derivative identity of §2: `∂_{A_{jl}} (∂_u^b g_{t, φ}) = ∂_{u_j} (∂_u^b g_{t, y_l φ})`. -/
theorem fderiv_mat_iterPartialU_dyadicBand {k m : ℕ} (part : RadialDyadicPartition m) (j : ℕ)
    {R_s : ℝ} (hR : 0 < R_s) (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall 0 R_s)ᶜ = 0)
    (b : OutputMultiIndex m) {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    (row : Fin m) (col : Fin k) (p : Mat k m × E m) :
    fderiv ℝ (fun A : Mat k m ↦ iterPartialU b (dyadicBand part j μ φ) (A, p.2)) p.1
        (Matrix.single row col (1 : ℝ)) =
      iterPartialU (row :: b) (dyadicBand part j μ (fun y ↦ y col * φ y)) p := by
  obtain ⟨M, hM⟩ := hφb
  have hsupp_ae : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Z k m) R_s :=
    ae_iff.mpr hsupp
  have hφ_on : ∃ M', ∀ x ∈ Metric.closedBall (0 : Z k m) R_s, |φ x.1| ≤ M' :=
    ⟨M, fun x _ ↦ hM x.1⟩
  have hψ_m : Measurable (fun y : E k ↦ y col * φ y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) col).continuous.measurable).mul hφm
  have hψ_on : ∃ M', ∀ x ∈ Metric.closedBall (0 : Z k m) R_s, |x.1 col * φ x.1| ≤ M' := by
    refine ⟨R_s * max M 0, fun x hx ↦ ?_⟩
    rw [abs_mul]
    have hx1 : |x.1 col| ≤ R_s := by
      have h1 : |x.1 col| ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 col
      have h2 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
      have h3 : ‖x‖ ≤ R_s := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      linarith
    exact mul_le_mul hx1 ((hM x.1).trans (le_max_left _ _)) (abs_nonneg _) hR.le
  rw [iterPartialU_dyadicBand_eq part j μ hsupp (row :: b) hψ_m hψ_on p]
  set H : Mat k m := Matrix.single row col (1 : ℝ)
  set F : Mat k m → ℝ := fun A ↦ iterPartialU b (dyadicBand part j μ φ) (A, p.2)
  have hF_diff : DifferentiableAt ℝ F p.1 := by
    have hcd := contDiff_iterPartialU b (contDiff_dyadicBand part j hR μ hsupp hφm ⟨M, hM⟩)
    exact (hcd.differentiable (by simp) p).comp p.1
      ((differentiableAt_id).prodMk (differentiableAt_const p.2))
  -- 1D curve t ↦ F (p.1 + t • H) has derivative fderiv ℝ F p.1 H at t = 0.
  have hcurve1 : HasDerivAt (fun t : ℝ ↦ F (p.1 + t • H)) (fderiv ℝ F p.1 H) 0 := by
    let l : ℝ →L[ℝ] Mat k m := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
    have hline : HasFDerivAt (fun t : ℝ ↦ p.1 + t • H) l 0 := by
      have : (fun t : ℝ ↦ p.1 + t • H) = fun t ↦ p.1 + l t := by
        funext t; simp [l]
      rw [this]
      exact l.hasFDerivAt.const_add p.1
    have hF' : HasFDerivAt F (fderiv ℝ F p.1) (p.1 + (0 : ℝ) • H) := by
      simpa only [zero_smul, add_zero] using hF_diff.hasFDerivAt
    have hcomp := hF'.comp (0 : ℝ) hline
    have hderiv := hcomp.hasDerivAt
    simpa [l, Function.comp_def] using hderiv
  rcases contDiff_and_bound_iterPartialKer part j b with ⟨hcd_g, hbd_g⟩
  obtain ⟨C₀, hC₀⟩ := hbd_g 0
  obtain ⟨C₁, hC₁⟩ := hbd_g 1
  set g : E m → ℝ := iterPartialKer b (part.kernel j)
  have hH_apply : ∀ x : Z k m, Matrix.toEuclideanLin H x.1 =
      x.1 col • EuclideanSpace.single row (1 : ℝ) := by
    intro x
    ext i
    change Matrix.mulVec (Matrix.single row col (1 : ℝ)) x.1.ofLp i =
      (x.1 col • EuclideanSpace.single row (1 : ℝ)) i
    simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases hi : i = row
    · subst hi
      rw [Finset.sum_eq_single col]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ col) h
    · simp [hi, Ne.symm hi]
  have hcurve_eq : (fun t : ℝ ↦ F (p.1 + t • H)) =
      fun t ↦ ∫ x : Z k m, φ x.1 * g (p.2 - PA (p.1 + t • H) x) ∂μ := by
    funext t
    exact iterPartialU_dyadicBand_eq part j μ hsupp b hφm hφ_on (p.1 + t • H, p.2)
  let G' : ℝ → Z k m → ℝ := fun t x ↦
    (x.1 col * φ x.1) * fderiv ℝ g (p.2 - PA (p.1 + t • H) x) (EuclideanSpace.single row (1 : ℝ))
  have hcurve2 : HasDerivAt (fun t : ℝ ↦ ∫ x : Z k m, φ x.1 * g (p.2 - PA (p.1 + t • H) x) ∂μ)
      (∫ x : Z k m, G' 0 x ∂μ) 0 := by
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x : Z k m ↦ φ x.1 * g (p.2 - PA (p.1 + t • H) x)) μ := by
      intro t
      have h1 : Measurable (fun x : Z k m ↦ φ x.1) := hφm.comp measurable_fst
      have h2 : Continuous (fun x : Z k m ↦ g (p.2 - PA (p.1 + t • H) x)) :=
        hcd_g.continuous.comp (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id)))
      exact (h1.mul h2.measurable).aestronglyMeasurable
    have hG'_meas : AEStronglyMeasurable (G' 0) μ := by
      have h1 : Measurable (fun x : Z k m ↦ x.1 col * φ x.1) := hψ_m.comp measurable_fst
      have h2 : Continuous (fun x : Z k m ↦
          fderiv ℝ g (p.2 - PA (p.1 + (0 : ℝ) • H) x) (EuclideanSpace.single row (1 : ℝ))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single row (1 : ℝ))).continuous.comp
          (hcd_g.continuous_fderiv (by simp))).comp
          (continuous_const.sub (continuous_PA.comp (continuous_const.prodMk continuous_id)))
      exact (h1.mul h2.measurable).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall hF_meas) (by
        refine Integrable.mono' (integrable_const (max M 0 * max C₀ 0)) (hF_meas 0) ?_
        filter_upwards [hsupp_ae] with x _
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hC₀ (p.2 - PA (p.1 + (0 : ℝ) • H) x)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        exact mul_le_mul ((hM x.1).trans (le_max_left _ _)) (h1.trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
      hG'_meas (by
        filter_upwards [hsupp_ae] with x hx t _
        rw [Real.norm_eq_abs, abs_mul]
        have hx1 : |x.1 col| ≤ R_s := by
          have h1 : |x.1 col| ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 col
          have h2 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
          have h3 : ‖x‖ ≤ R_s := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          linarith
        have h1 := hC₁ (p.2 - PA (p.1 + t • H) x)
        rw [norm_iteratedFDeriv_one] at h1
        have h2 : |fderiv ℝ g (p.2 - PA (p.1 + t • H) x) (EuclideanSpace.single row (1 : ℝ))| ≤ max C₁ 0 := by
          calc |fderiv ℝ g (p.2 - PA (p.1 + t • H) x) (EuclideanSpace.single row (1 : ℝ))|
              = ‖fderiv ℝ g (p.2 - PA (p.1 + t • H) x) (EuclideanSpace.single row (1 : ℝ))‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ g (p.2 - PA (p.1 + t • H) x)‖ * ‖EuclideanSpace.single row (1 : ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ g (p.2 - PA (p.1 + t • H) x)‖ := by
                simp [EuclideanSpace.single, PiLp.norm_single]
            _ ≤ max C₁ 0 := h1.trans (le_max_left _ _)
        have h3 : |x.1 col * φ x.1| ≤ R_s * max M 0 := by
          rw [abs_mul]
          exact mul_le_mul hx1 ((hM x.1).trans (le_max_left _ _)) (abs_nonneg _) hR.le
        exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity))
      (integrable_const (R_s * max M 0 * max C₁ 0)) (by
        refine Eventually.of_forall fun x t _ ↦ ?_
        have harg : (fun s : ℝ ↦ p.2 - PA (p.1 + s • H) x) =
            fun s ↦ (p.2 - PA p.1 x) + s • (x.1 col • EuclideanSpace.single row (1 : ℝ)) := by
          funext s
          simp only [PA, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hH_apply]
          abel
        have hline : HasDerivAt (fun s : ℝ ↦ p.2 - PA (p.1 + s • H) x)
            (x.1 col • EuclideanSpace.single row (1 : ℝ)) t := by
          rw [harg]
          simpa using ((hasDerivAt_id t).smul_const (x.1 col • EuclideanSpace.single row (1 : ℝ))).const_add
            (p.2 - PA p.1 x)
        have hg' : HasFDerivAt g (fderiv ℝ g (p.2 - PA (p.1 + t • H) x)) (p.2 - PA (p.1 + t • H) x) :=
          (hcd_g.differentiable (by simp) _).hasFDerivAt
        have hcomp := (hg'.comp_hasDerivAt t hline).const_mul (φ x.1)
        have hval : φ x.1 * (fderiv ℝ g (p.2 - PA (p.1 + t • H) x))
            (x.1 col • EuclideanSpace.single row (1 : ℝ)) = G' t x := by
          dsimp only [G']
          rw [map_smul, smul_eq_mul]
          ring
        rwa [hval] at hcomp)).2
  rw [hcurve_eq] at hcurve1
  have heq := hcurve1.unique hcurve2
  dsimp only [G', g] at heq
  simp only [zero_smul, add_zero] at heq
  exact heq

end SparseCovers
