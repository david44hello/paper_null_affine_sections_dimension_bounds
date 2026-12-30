-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec2Setup

/-!
# Section 2: Maximal minor selection (`Sec2Minor`)

Given `CutoffGain ctx (i - 1)` and assuming `¬ CutoffGain ctx i` for `1 ≤ i < α`, extracts a
subsequence, a multi-index `b` of length `i - 1`, a coordinate `coord : Fin m`, weights `φ`,
a maximal rank `h ∈ {0, ..., k}`, `h` horizontal columns `cols`, `h + 1` row weights `φ_rows`,
a uniform exponent `κ > 0`, and good sets `S q` of subpower-inverse mass where `|T(φ)|` and the
`(h + 1) × (h + 1)` minor determinant are bounded below by `ℓ^{o(1)}` while every augmented
`(h + 2) × (h + 2)` minor exceeds `ℓ^κ` on mass at most `ℓ^κ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- The `(h + 1) × (h + 1)` minor matrix formed from row weights `φ_rows` using the first column
`T(φ_d)` and the `h` horizontal columns `T(y_{cols r} φ_d)`. -/
def minorMatrix {m k h : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) (coord : Fin m)
    (cols : Fin h ↪ Fin k) (φ_rows : Fin (h + 1) → E k → ℝ) (p : Mat k m × E m) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  fun d c ↦
    Fin.cases
      (ctx.bandJ q (coord :: b) (φ_rows d) p)
      (fun r ↦ ctx.bandJ q (coord :: b) (fun y ↦ y (cols r) * φ_rows d y) p)
      c

/-- The `(h + 2) × (h + 2)` augmented minor matrix extending `minorMatrix` by one extra row `ψ`
and one extra horizontal column `col_e`. -/
def augMinorMatrix {m k h : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) (coord : Fin m)
    (cols : Fin h ↪ Fin k) (φ_rows : Fin (h + 1) → E k → ℝ)
    (ψ : E k → ℝ) (col_e : Fin k) (p : Mat k m × E m) :
    Matrix (Fin (h + 2)) (Fin (h + 2)) ℝ :=
  fun d c ↦
    let rowWt : E k → ℝ :=
      if hd : d.val < h + 1 then φ_rows ⟨d.val, hd⟩ else ψ
    if hc0 : c.val = 0 then
      ctx.bandJ q (coord :: b) rowWt p
    else if hc1 : c.val - 1 < h then
      ctx.bandJ q (coord :: b) (fun y ↦ y (cols ⟨c.val - 1, hc1⟩) * rowWt y) p
    else
      ctx.bandJ q (coord :: b) (fun y ↦ y col_e * rowWt y) p

/-! ### Private helper lemmas for maximal minor extraction -/

private theorem exists_const_subseq_of_finite {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ (y : β) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ n, f (ψ n) = y := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hfreq : ∃ᶠ n in atTop, f n = y :=
    Nat.frequently_atTop_iff_infinite.mpr
      ((Set.infinite_coe_iff.mp hy).mono fun n hn ↦ by simpa using hn)
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨y, ψ, hψ_mono, hψ⟩

private theorem list_eq_ofFn_of_length {α : Type*} {d : ℕ} (l : List α) (hl : l.length = d) :
    ∃ f : Fin d → α, l = List.ofFn f := by
  subst hl
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem isInvSubpower_rpow_inv_succ {ℓ : ℕ → ℝ}
    (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) :
    IsInvSubpower ℓ (fun q ↦ (ℓ q) ^ (1 / ((q : ℝ) + 1))) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun q hq ↦ ?_⟩
  apply Real.rpow_le_rpow_of_exponent_ge (hℓ_pos q).1 (hℓ_pos q).2
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hq1]
  have hNq : (N : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hmul : (N : ℝ) * ε ≤ (q : ℝ) * ε := mul_le_mul_of_nonneg_right hNq hε.le
  linarith

private theorem isInvSubpower_comp_subseq {ℓ f : ℕ → ℝ} (hf : IsInvSubpower ℓ f)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    IsInvSubpower (ℓ ∘ sub) (f ∘ sub) :=
  fun ε hε ↦ hsub.tendsto_atTop.eventually (hf ε hε)

private theorem isInvSubpower_min {ℓ f g : ℕ → ℝ}
    (hf : IsInvSubpower ℓ f) (hg : IsInvSubpower ℓ g) :
    IsInvSubpower ℓ (fun q ↦ min (f q) (g q)) :=
  fun ε hε ↦ ((hf ε hε).and (hg ε hε)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2

private theorem isInvSubpower_mul {ℓ f g : ℕ → ℝ}
    (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hf : IsInvSubpower ℓ f) (hg : IsInvSubpower ℓ g) :
    IsInvSubpower ℓ (fun q ↦ f q * g q) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with q hfq hgq
  have hℓ : 0 < ℓ q := (hℓ_pos q).1
  have hnn : 0 ≤ (ℓ q) ^ (ε / 2) := Real.rpow_nonneg hℓ.le _
  calc (ℓ q) ^ ε = (ℓ q) ^ (ε / 2 + ε / 2) := by rw [add_halves]
    _ = (ℓ q) ^ (ε / 2) * (ℓ q) ^ (ε / 2) := Real.rpow_add hℓ _ _
    _ ≤ f q * g q := mul_le_mul hfq hgq hnn (hnn.trans hfq)

private theorem isInvSubpower_inv_of_subpower {ℓ f : ℕ → ℝ}
    (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hf_pos : ∀ᶠ q in atTop, 0 < f q) (hf : IsSubpower ℓ f) :
    IsInvSubpower ℓ (fun q ↦ (f q)⁻¹) := by
  intro ε hε
  filter_upwards [hf_pos, hf ε hε] with q hpos hle
  have hℓ : 0 ≤ ℓ q := (hℓ_pos q).1.le
  calc (ℓ q) ^ ε = ((ℓ q) ^ (-ε))⁻¹ := by rw [Real.rpow_neg hℓ, inv_inv]
    _ ≤ (f q)⁻¹ := inv_anti₀ hpos hle

private theorem isSubpower_jMax_succ {m k : ℕ} (ctx : Sec2Data m k) :
    IsSubpower ctx.ℓ (fun q ↦ ((ctx.jMax q : ℝ) + 1)) := by
  let C : ℝ := max 1 (ctx.a / Real.log 2)
  have hC_sub : IsSubpower ctx.ℓ (fun _ ↦ C) :=
    IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C
  have hlog_sub : IsSubpower ctx.ℓ (fun q ↦ 1 + |Real.log (ctx.ℓ q)|) :=
    IsSubpower.log_abs ctx.hℓ_pos ctx.hℓ_zero
  have hprod_sub : IsSubpower ctx.ℓ (fun q ↦ C * (1 + |Real.log (ctx.ℓ q)|)) :=
    IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ le_trans zero_le_one (le_max_left _ _))
      (Eventually.of_forall fun _ ↦ by positivity)
      hC_sub hlog_sub
  refine IsSubpower.mono hprod_sub (Eventually.of_forall fun q ↦ ?_)
  have hj : (ctx.ℓ q) ^ ctx.a ≤ (2 : ℝ) ^ (-(ctx.jMax q : ℤ)) :=
    (ctx.jMax_spec q (ctx.jMax q)).mp le_rfl
  have hlog : Real.log ((ctx.ℓ q) ^ ctx.a) ≤ Real.log ((2 : ℝ) ^ (-(ctx.jMax q : ℤ))) :=
    Real.log_le_log (Real.rpow_pos_of_pos (ctx.hℓ_pos q).1 ctx.a) hj
  rw [Real.log_rpow (ctx.hℓ_pos q).1, Real.log_zpow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj_mul : (ctx.jMax q : ℝ) * Real.log 2 ≤ ctx.a * |Real.log (ctx.ℓ q)| := by
    rw [Int.cast_neg, Int.cast_natCast] at hlog
    have hneg : -Real.log (ctx.ℓ q) ≤ |Real.log (ctx.ℓ q)| := neg_le_abs _
    have hmul_a : ctx.a * (-Real.log (ctx.ℓ q)) ≤ ctx.a * |Real.log (ctx.ℓ q)| :=
      mul_le_mul_of_nonneg_left hneg ctx.ha.le
    linarith
  have hj_le : (ctx.jMax q : ℝ) ≤ (ctx.a / Real.log 2) * |Real.log (ctx.ℓ q)| := by
    rw [div_mul_eq_mul_div₀, le_div_iff₀ hlog2]
    exact hj_mul
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : ctx.a / Real.log 2 ≤ C := le_max_right _ _
  have hmul_C : (ctx.a / Real.log 2) * |Real.log (ctx.ℓ q)| ≤ C * |Real.log (ctx.ℓ q)| :=
    mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)
  linarith

private theorem isCompact_matBox (k m : ℕ) (B : ℝ) : IsCompact (matBox k m B) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : matBox k m B = ⋂ (i : Fin m) (j : Fin k), {A : Mat k m | |A i j| ≤ B} := by
      ext A; simp [matBox]
    rw [h1]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Mat k m)]
    refine ⟨max B 0, fun A hA ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right B 0)]
    intro i j
    simpa [Real.norm_eq_abs] using (hA i j).trans (le_max_left B 0)

private theorem exists_finiteKernel_ae_eq {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    ∃ (ν' : ProbabilityTheory.Kernel (Mat k m) (E m))
      (_ : ProbabilityTheory.IsFiniteKernel ν'),
      ctx.Λ q = jointOutputMeasure (ctx.ξ q) ν' ∧
      (∀ A, ν' A univ ≤ ENNReal.ofReal (ctx.M_ν q)) ∧
      (∀ A, ν' A (Metric.closedBall (0 : E m) ctx.R_o)ᶜ = 0) := by
  classical
  let G : Set (Mat k m) :=
    {A | ctx.ν q A (Metric.closedBall (0 : E m) ctx.R_o)ᶜ ≤ 0 ∧
      ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q)}
  have hG1 : MeasurableSet {A : Mat k m |
      ctx.ν q A (Metric.closedBall (0 : E m) ctx.R_o)ᶜ ≤ 0} :=
    (ProbabilityTheory.Kernel.measurable_coe (ctx.ν q)
      measurableSet_closedBall.compl) measurableSet_Iic
  have hG2 : MeasurableSet {A : Mat k m | ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q)} :=
    (ProbabilityTheory.Kernel.measurable_coe (ctx.ν q) MeasurableSet.univ) measurableSet_Iic
  have hG_meas : MeasurableSet G := hG1.inter hG2
  let ν' : ProbabilityTheory.Kernel (Mat k m) (E m) :=
    ProbabilityTheory.Kernel.piecewise hG_meas (ctx.ν q) 0
  have hν'_univ : ∀ A, ν' A univ ≤ ENNReal.ofReal (ctx.M_ν q) := by
    intro A
    dsimp only [ν']
    rw [ProbabilityTheory.Kernel.piecewise_apply']
    split_ifs with hA
    · exact hA.2
    · simp
  have hν'_supp : ∀ A, ν' A (Metric.closedBall (0 : E m) ctx.R_o)ᶜ = 0 := by
    intro A
    dsimp only [ν']
    rw [ProbabilityTheory.Kernel.piecewise_apply']
    split_ifs with hA
    · exact nonpos_iff_eq_zero.mp hA.1
    · simp
  have hfin : ProbabilityTheory.IsFiniteKernel ν' :=
    ⟨⟨ENNReal.ofReal (ctx.M_ν q), ENNReal.ofReal_lt_top, hν'_univ⟩⟩
  have h_ae : (fun A ↦ (ctx.ν q A).map (Prod.mk A)) =ᵐ[ctx.ξ q]
      (fun A ↦ (ν' A).map (Prod.mk A)) := by
    filter_upwards [(ctx.h_supp q).2.2.2.2.2] with A hA
    have hAG : A ∈ G := ⟨hA.1.le, hA.2⟩
    simp [ν', ProbabilityTheory.Kernel.piecewise_apply, hAG]
  exact ⟨ν', hfin, Measure.bind_congr_right h_ae, hν'_univ, hν'_supp⟩

private theorem Λ_univ_le {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    ctx.Λ q univ ≤ ENNReal.ofReal (ctx.M_ν q * ctx.M_ξ q) := by
  obtain ⟨ν', hfin, hΛ_eq, hν'_univ, _⟩ := exists_finiteKernel_ae_eq ctx q
  haveI : ProbabilityTheory.IsFiniteKernel ν' := hfin
  rw [hΛ_eq, jointOutputMeasure_apply (ctx.ξ q) ν' MeasurableSet.univ]
  calc ∫⁻ A, ν' A (Prod.mk A ⁻¹' univ) ∂(ctx.ξ q)
      ≤ ∫⁻ _, ENNReal.ofReal (ctx.M_ν q) ∂(ctx.ξ q) :=
        lintegral_mono fun A ↦ by simpa only [preimage_univ] using hν'_univ A
    _ = ENNReal.ofReal (ctx.M_ν q) * ctx.ξ q univ := lintegral_const _
    _ ≤ ENNReal.ofReal (ctx.M_ν q) * ENNReal.ofReal (ctx.M_ξ q) := by
        gcongr
        exact (ctx.h_supp q).2.2.2.1
    _ = ENNReal.ofReal (ctx.M_ν q * ctx.M_ξ q) :=
        (ENNReal.ofReal_mul (ctx.h_nn q).2.2.2.2.2.1).symm

private theorem isFiniteMeasure_Λ {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    IsFiniteMeasure (ctx.Λ q) :=
  ⟨(Λ_univ_le ctx q).trans_lt ENNReal.ofReal_lt_top⟩

private theorem isFiniteMeasure_μ {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    IsFiniteMeasure (ctx.μ q) :=
  ⟨(ctx.h_supp q).2.1.trans_lt ENNReal.ofReal_lt_top⟩

private theorem Λ_supp_compl_eq_zero {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    ctx.Λ q (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ = 0 := by
  obtain ⟨ν', hfin, hΛ_eq, _, hν'_supp⟩ := exists_finiteKernel_ae_eq ctx q
  haveI : ProbabilityTheory.IsFiniteKernel ν' := hfin
  have hK_compact : IsCompact (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o) :=
    (isCompact_matBox k m ctx.B_chart).prod (isCompact_closedBall (0 : E m) ctx.R_o)
  have hK_meas : MeasurableSet (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ :=
    hK_compact.isClosed.measurableSet.compl
  rw [hΛ_eq, jointOutputMeasure_apply (ctx.ξ q) ν' hK_meas]
  have h_ae_zero : (fun A ↦ ν' A (Prod.mk A ⁻¹'
      (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ)) =ᵐ[ctx.ξ q]
      fun _ ↦ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (ctx.h_supp q).2.2.1] with A hA
    rw [mem_compl_iff, not_not] at hA
    have hpre : Prod.mk A ⁻¹'
        (matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o)ᶜ =
        (Metric.closedBall (0 : E m) ctx.R_o)ᶜ := by
      ext u
      simp [hA]
    rw [hpre]
    exact hν'_supp A
  rw [lintegral_congr_ae h_ae_zero, lintegral_zero]

private theorem integrable_Λ_of_continuous {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    {g : Mat k m × E m → ℝ} (hg : Continuous g) :
    Integrable g (ctx.Λ q) := by
  haveI : IsFiniteMeasure (ctx.Λ q) := isFiniteMeasure_Λ ctx q
  let K : Set (Mat k m × E m) := matBox k m ctx.B_chart ×ˢ Metric.closedBall (0 : E m) ctx.R_o
  have hK : IsCompact K :=
    (isCompact_matBox k m ctx.B_chart).prod (isCompact_closedBall (0 : E m) ctx.R_o)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Λ_supp_compl_eq_zero ctx q)] with p hp
  rw [mem_compl_iff, not_not] at hp
  exact hC p hp

private def dirVecs (k : ℕ) {m : ℕ} : (b : OutputMultiIndex m) → Fin b.length → Mat k m × E m
  | [] => Fin.elim0
  | coord :: rest =>
      Fin.cons ((0 : Mat k m), EuclideanSpace.single coord (1 : ℝ)) (dirVecs k rest)

private theorem norm_dirVecs_le_one (k : ℕ) {m : ℕ} (b : OutputMultiIndex m) (r : Fin b.length) :
    ‖dirVecs k b r‖ ≤ 1 := by
  induction b with
  | nil => exact Fin.elim0 r
  | cons coord rest ih =>
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp [dirVecs, EuclideanSpace.single, Prod.norm_mk, PiLp.norm_single]
    · simpa [dirVecs] using ih r'

private theorem partialU_of_hasFDerivAt {k m : ℕ} (coord : Fin m)
    {g : Mat k m × E m → ℝ} {g' : Mat k m × E m →L[ℝ] ℝ} (p : Mat k m × E m)
    (hg : HasFDerivAt g g' p) :
    partialU coord g p =
      g' ((0 : Mat k m), EuclideanSpace.single coord (1 : ℝ)) := by
  unfold partialU
  have hcomp : HasFDerivAt (g ∘ fun u : E m ↦ (p.1, u))
      (g'.comp (ContinuousLinearMap.inr ℝ (Mat k m) (E m))) p.2 :=
    hg.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  change fderiv ℝ (g ∘ fun u : E m ↦ (p.1, u)) p.2 (EuclideanSpace.single coord (1 : ℝ)) = _
  rw [hcomp.fderiv]
  rfl

private theorem iterPartialU_eq_iteratedFDeriv {k m : ℕ} (b : OutputMultiIndex m)
    {f : Mat k m × E m → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    iterPartialU b f = fun p ↦ iteratedFDeriv ℝ b.length f p (dirVecs k b) := by
  induction b with
  | nil =>
    funext p
    simp [iterPartialU, dirVecs]
  | cons coord rest ih =>
    funext p
    have hft := (contDiff_infty.mp hf (rest.length + 1)).ftaylorSeries.fderiv rest.length
      (by exact_mod_cast Nat.lt_succ_self rest.length) p
    have hhas :
        HasFDerivAt (fun y ↦ iteratedFDeriv ℝ rest.length f y (dirVecs k rest))
          (((iteratedFDeriv ℝ (rest.length + 1) f p).curryLeft).flipMultilinear
            (dirVecs k rest)) p :=
      hft.continuousMultilinear_apply_const (dirVecs k rest)
    change partialU coord (iterPartialU rest f) p =
      iteratedFDeriv ℝ (rest.length + 1) f p (dirVecs k (coord :: rest))
    rw [ih, partialU_of_hasFDerivAt coord p hhas]
    rfl

private theorem abs_iterPartialU_le_norm_iteratedFDeriv {k m : ℕ} (b : OutputMultiIndex m)
    {f : Mat k m × E m → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Mat k m × E m) :
    |iterPartialU b f p| ≤ ‖iteratedFDeriv ℝ b.length f p‖ := by
  rw [iterPartialU_eq_iteratedFDeriv b hf, ← Real.norm_eq_abs]
  have h := (iteratedFDeriv ℝ b.length f p).le_opNorm_mul_prod_of_le
    (b := fun _ ↦ (1 : ℝ)) (norm_dirVecs_le_one k b)
  simpa using h

private theorem continuous_iterPartialU {k m : ℕ} (b : OutputMultiIndex m)
    {f : Mat k m × E m → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (iterPartialU b f) := by
  rw [iterPartialU_eq_iteratedFDeriv b hf]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ b.length f) :=
    (contDiff_infty.mp hf (b.length + 1)).differentiable_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self b.length)
  exact (hdiff.continuousMultilinear_apply_const (dirVecs k b)).continuous

private theorem contDiff_dyadicBand_ctx {m k : ℕ} (ctx : Sec2Data m k) (q j : ℕ)
    {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (dyadicBand ctx.part j (ctx.μ q) φ) := by
  haveI : IsFiniteMeasure (ctx.μ q) := isFiniteMeasure_μ ctx q
  exact contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) (ctx.h_supp q).1 hφm hφb

private theorem contDiff_dyadicBand_mul_coord_ctx {m k : ℕ} (ctx : Sec2Data m k) (q j : ℕ)
    (col : Fin k) {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (dyadicBand ctx.part j (ctx.μ q) (fun y ↦ y col * φ y)) := by
  haveI : IsFiniteMeasure (ctx.μ q) := isFiniteMeasure_μ ctx q
  let φ_tr : E k → ℝ :=
    Set.indicator (Metric.closedBall (0 : E k) ctx.R_s) (fun y ↦ y col * φ y)
  have h_eq : dyadicBand ctx.part j (ctx.μ q) (fun y ↦ y col * φ y) =
      dyadicBand ctx.part j (ctx.μ q) φ_tr := by
    funext p
    unfold dyadicBand
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (ctx.h_supp q).1] with x hx
    rw [mem_compl_iff, not_not, mem_closedBall_zero_iff, Prod.norm_def] at hx
    have hx1 : x.1 ∈ Metric.closedBall (0 : E k) ctx.R_s := by
      rw [mem_closedBall_zero_iff]
      exact (le_max_left ‖x.1‖ ‖x.2‖).trans hx
    simp [φ_tr, Set.indicator, hx1]
  rw [h_eq]
  have h_col_cont : Continuous (fun y : E k ↦ y col) := by fun_prop
  have h_meas : Measurable φ_tr :=
    (h_col_cont.measurable.mul hφm).indicator measurableSet_closedBall
  have h_bdd : ∃ M, ∀ y, |φ_tr y| ≤ M := by
    refine ⟨ctx.R_s, fun y ↦ ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : E k) ctx.R_s
    · simp only [φ_tr, Set.indicator_of_mem hy, abs_mul]
      rw [mem_closedBall_zero_iff] at hy
      have hy_col : |y col| ≤ ctx.R_s := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y col).trans hy
      calc |y col| * |φ y| ≤ ctx.R_s * 1 :=
            mul_le_mul hy_col (hφb y) (abs_nonneg _) ctx.hR_s.le
        _ = ctx.R_s := mul_one _
    · simp only [φ_tr, Set.indicator, hy, ↓reduceIte, abs_zero]
      exact ctx.hR_s.le
  exact contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) (ctx.h_supp q).1 h_meas h_bdd

private theorem continuous_bandJ {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1) :
    Continuous (ctx.bandJ q b φ) := by
  unfold Sec2Data.bandJ truncSum
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_iterPartialU b (contDiff_dyadicBand_ctx ctx q j hφm ⟨1, hφb⟩)

private theorem continuous_bandJ_mul_coord {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) (col : Fin k)
    {φ : E k → ℝ} (hφm : Measurable φ) (hφb : ∀ y, |φ y| ≤ 1) :
    Continuous (ctx.bandJ q b (fun y ↦ y col * φ y)) := by
  unfold Sec2Data.bandJ truncSum
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_iterPartialU b (contDiff_dyadicBand_mul_coord_ctx ctx q j col hφm hφb)

private theorem continuous_augMinorMatrix_det {m k h : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    (b : OutputMultiIndex m) (coord : Fin m)
    (cols : Fin h ↪ Fin k) (φ_rows : Fin (h + 1) → E k → ℝ)
    (hφ_rows : ∀ d, Measurable (φ_rows d) ∧ ∀ y, |φ_rows d y| ≤ 1)
    (ψ : E k → ℝ) (hψm : Measurable ψ) (hψb : ∀ y, |ψ y| ≤ 1) (col_e : Fin k) :
    Continuous (fun p ↦ (augMinorMatrix ctx q b coord cols φ_rows ψ col_e p).det) := by
  refine Continuous.matrix_det (continuous_pi fun d ↦ continuous_pi fun c ↦ ?_)
  let rowWt : E k → ℝ := if hd : d.val < h + 1 then φ_rows ⟨d.val, hd⟩ else ψ
  have hrow : Measurable rowWt ∧ ∀ y, |rowWt y| ≤ 1 := by
    dsimp only [rowWt]
    split_ifs with hd
    · exact hφ_rows ⟨d.val, hd⟩
    · exact ⟨hψm, hψb⟩
  by_cases hc0 : c.val = 0
  · have heq : (fun p ↦ augMinorMatrix ctx q b coord cols φ_rows ψ col_e p d c) =
        ctx.bandJ q (coord :: b) rowWt := by
      funext p
      dsimp only [augMinorMatrix, rowWt]
      rw [dif_pos hc0]
    rw [heq]
    exact continuous_bandJ ctx q (coord :: b) hrow.1 hrow.2
  · by_cases hc1 : c.val - 1 < h
    · have heq : (fun p ↦ augMinorMatrix ctx q b coord cols φ_rows ψ col_e p d c) =
          ctx.bandJ q (coord :: b) (fun y ↦ y (cols ⟨c.val - 1, hc1⟩) * rowWt y) := by
        funext p
        dsimp only [augMinorMatrix, rowWt]
        rw [dif_neg hc0, dif_pos hc1]
      rw [heq]
      exact continuous_bandJ_mul_coord ctx q (coord :: b) (cols ⟨c.val - 1, hc1⟩) hrow.1 hrow.2
    · have heq : (fun p ↦ augMinorMatrix ctx q b coord cols φ_rows ψ col_e p d c) =
          ctx.bandJ q (coord :: b) (fun y ↦ y col_e * rowWt y) := by
        funext p
        dsimp only [augMinorMatrix, rowWt]
        rw [dif_neg hc0, dif_neg hc1]
      rw [heq]
      exact continuous_bandJ_mul_coord ctx q (coord :: b) col_e hrow.1 hrow.2

private theorem bandJ_l2_subpower {m k : ℕ} (ctx : Sec2Data m k)
    (b_full : OutputMultiIndex m) (hb_α : (b_full.length : ℝ) < ctx.α)
    (φ : ℕ → E k → ℝ) (hφ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1) :
    ∃ E2 : ℕ → ℝ, (∀ q, 0 ≤ E2 q) ∧ IsSubpower ctx.ℓ E2 ∧
      ∀ q, ∫ p, (ctx.bandJ q b_full (φ q) p) ^ 2 ∂(ctx.Λ q) ≤ E2 q := by
  obtain ⟨C_band, hC_pos, hC_band⟩ :=
    ctx.hBand.band_sup_sq ctx.B_chart ctx.R_s ctx.R_o 1
      ctx.hB_chart ctx.hR_s ctx.hR_o zero_lt_one
      b_full.length ctx.θ ctx.D ctx.B_out ctx.hθ0 ctx.hθk
  let K : ℕ → ℝ := fun q ↦
    C_band * (ctx.C_μ q + ctx.M_μ q) ^ 2 * (ctx.C_ν q + ctx.M_ν q) * (ctx.C_ξ q + ctx.M_ξ q)
  have hK_nn : ∀ q, 0 ≤ K q := by
    intro q
    rcases ctx.h_nn q with ⟨hMμ, _, hCμ, hMξ, hCξ, hMν, _, hCν⟩
    positivity
  let E2 : ℕ → ℝ := fun q ↦ ((ctx.jMax q : ℝ) + 1) ^ 2 * K q
  have hE2_nn : ∀ q, 0 ≤ E2 q := fun q ↦ mul_nonneg (sq_nonneg _) (hK_nn q)
  have hK_sub : IsSubpower ctx.ℓ K := by
    rcases ctx.h_sub with ⟨hMμ_s, _, hCμ_s, hMξ_s, hCξ_s, hMν_s, _, hCν_s⟩
    have h1 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_μ q + ctx.M_μ q) :=
      IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero hCμ_s hMμ_s
    have h1_sq : IsSubpower ctx.ℓ (fun q ↦ (ctx.C_μ q + ctx.M_μ q) ^ 2) := by
      simpa only [sq] using IsSubpower.mul ctx.hℓ_pos
        (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.1 (ctx.h_nn q).1)
        (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.1 (ctx.h_nn q).1)
        h1 h1
    have hC1 : IsSubpower ctx.ℓ (fun q ↦ C_band * (ctx.C_μ q + ctx.M_μ q) ^ 2) :=
      IsSubpower.mul ctx.hℓ_pos
        (Eventually.of_forall fun _ ↦ hC_pos.le)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C_band) h1_sq
    have h2 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_ν q + ctx.M_ν q) :=
      IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero hCν_s hMν_s
    have hC12 : IsSubpower ctx.ℓ
        (fun q ↦ C_band * (ctx.C_μ q + ctx.M_μ q) ^ 2 * (ctx.C_ν q + ctx.M_ν q)) :=
      IsSubpower.mul ctx.hℓ_pos
        (Eventually.of_forall fun _ ↦ mul_nonneg hC_pos.le (sq_nonneg _))
        (Eventually.of_forall fun q ↦
          add_nonneg (ctx.h_nn q).2.2.2.2.2.2.2 (ctx.h_nn q).2.2.2.2.2.1)
        hC1 h2
    have h3 : IsSubpower ctx.ℓ (fun q ↦ ctx.C_ξ q + ctx.M_ξ q) :=
      IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero hCξ_s hMξ_s
    exact IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun q ↦ mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg _))
        (add_nonneg (ctx.h_nn q).2.2.2.2.2.2.2 (ctx.h_nn q).2.2.2.2.2.1))
      (Eventually.of_forall fun q ↦ add_nonneg (ctx.h_nn q).2.2.2.2.1 (ctx.h_nn q).2.2.2.1)
      hC12 h3
  have hj_sub : IsSubpower ctx.ℓ (fun q ↦ ((ctx.jMax q : ℝ) + 1) ^ 2) := by
    have hj1 := isSubpower_jMax_succ ctx
    simpa only [sq] using IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by positivity)
      hj1 hj1
  have hE2_sub : IsSubpower ctx.ℓ E2 :=
    IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hK_nn)
      hj_sub hK_sub
  refine ⟨E2, hE2_nn, hE2_sub, fun q ↦ ?_⟩
  let s := Finset.range (ctx.jMax q + 1)
  let g : ℕ → Mat k m × E m → ℝ := fun j ↦
    iterPartialU b_full (dyadicBand ctx.part j (ctx.μ q) (φ q))
  have hg_cont : ∀ j, Continuous (g j) := fun j ↦
    continuous_iterPartialU b_full (contDiff_dyadicBand_ctx ctx q j (hφ q).1 ⟨1, (hφ q).2⟩)
  have hg2_int : ∀ j, Integrable (fun p ↦ (g j p) ^ 2) (ctx.Λ q) := fun j ↦
    integrable_Λ_of_continuous ctx q ((hg_cont j).pow 2)
  have hband_int : Integrable (fun p ↦ (ctx.bandJ q b_full (φ q) p) ^ 2) (ctx.Λ q) :=
    integrable_Λ_of_continuous ctx q ((continuous_bandJ ctx q b_full (hφ q).1 (hφ q).2).pow 2)
  have hsum_int : Integrable (fun p ↦ ∑ j ∈ s, (g j p) ^ 2) (ctx.Λ q) :=
    integrable_Λ_of_continuous ctx q (continuous_finsetSum s fun j _ ↦ (hg_cont j).pow 2)
  have hpt : ∀ p, (ctx.bandJ q b_full (φ q) p) ^ 2 ≤
      ((ctx.jMax q : ℝ) + 1) * ∑ j ∈ s, (g j p) ^ 2 := by
    intro p
    have hcs : (∑ j ∈ s, g j p) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (g j p) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : (s.card : ℝ) = (ctx.jMax q : ℝ) + 1 := by simp [s]
    rw [hcard] at hcs
    exact hcs
  have hint_le : ∫ p, (ctx.bandJ q b_full (φ q) p) ^ 2 ∂(ctx.Λ q) ≤
      ((ctx.jMax q : ℝ) + 1) * ∑ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q) := by
    calc ∫ p, (ctx.bandJ q b_full (φ q) p) ^ 2 ∂(ctx.Λ q)
        ≤ ∫ p, ((ctx.jMax q : ℝ) + 1) * ∑ j ∈ s, (g j p) ^ 2 ∂(ctx.Λ q) :=
          integral_mono hband_int (hsum_int.const_mul _) hpt
      _ = ((ctx.jMax q : ℝ) + 1) * ∫ p, (∑ j ∈ s, (g j p) ^ 2) ∂(ctx.Λ q) :=
          integral_const_mul _ _
      _ = ((ctx.jMax q : ℝ) + 1) * ∑ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q) := by
          rw [integral_finsetSum s fun j _ ↦ hg2_int j]
  have hterm_le : ∀ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q) ≤ K q := by
    intro j hj_mem
    have hj_le : j ≤ ctx.jMax q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hfin_j := ctx.h_fin q j ((ctx.jMax_spec q j).mp hj_le)
    have hsupp_q := ctx.h_supp q
    have hnn_q := ctx.h_nn q
    have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    have ht_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hξ_ball : BallBoundAt (ctx.ξ q) ((m * k : ℝ) - ctx.θ) (ctx.C_ξ q)
        ((2 : ℝ) ^ (-(j : ℤ))) :=
      hsupp_q.2.2.2.2.1 _ ht_pos ht_le
    have hν_ae : ∀ᵐ A ∂(ctx.ξ q), ctx.ν q A (Metric.closedBall 0 ctx.R_o)ᶜ = 0 ∧
        ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q) ∧
        BallBoundAt (ctx.ν q A) ctx.B_out (ctx.C_ν q) ((2 : ℝ) ^ (-(j : ℤ))) := by
      filter_upwards [hsupp_q.2.2.2.2.2, hfin_j.2] with A ⟨h1, h2⟩ h3
      exact ⟨h1, h2, h3⟩
    have hsup := hC_band j (ctx.μ q) (ctx.ξ q) (ctx.ν q)
      (ctx.M_μ q) (ctx.C_μ q) (ctx.M_ξ q) (ctx.C_ξ q) (ctx.M_ν q) (ctx.C_ν q) (φ q)
      hnn_q.1 hnn_q.2.2.1 hnn_q.2.2.2.1 hnn_q.2.2.2.2.1 hnn_q.2.2.2.2.2.1 hnn_q.2.2.2.2.2.2.2
      hsupp_q.1 hsupp_q.2.1 hfin_j.1 hsupp_q.2.2.1 hsupp_q.2.2.2.1 hξ_ball hν_ae
      (hφ q).1 (hφ q).2
    have hdiff_j : ContDiff ℝ (⊤ : ℕ∞) (dyadicBand ctx.part j (ctx.μ q) (φ q)) :=
      contDiff_dyadicBand_ctx ctx q j (hφ q).1 ⟨1, (hφ q).2⟩
    have hlint : ∫⁻ p, ENNReal.ofReal ((g j p) ^ 2) ∂(ctx.Λ q) ≤
        ENNReal.ofReal (K q *
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ((ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ) -
            (b_full.length : ℝ)))) := by
      refine (lintegral_mono fun p ↦ ?_).trans hsup
      have habs : |g j p| ≤ ‖iteratedFDeriv ℝ b_full.length
          (dyadicBand ctx.part j (ctx.μ q) (φ q)) p‖ :=
        abs_iterPartialU_le_norm_iteratedFDeriv b_full hdiff_j p
      have hsq : (g j p) ^ 2 ≤ ‖iteratedFDeriv ℝ b_full.length
          (dyadicBand ctx.part j (ctx.μ q) (φ q)) p‖ ^ 2 := by
        rw [← sq_abs (g j p), sq, sq]
        exact mul_le_mul habs habs (abs_nonneg _) (norm_nonneg _)
      have hdist : dist p p ≤ 1 * ((2 : ℝ) ^ (-(j : ℤ))) := by
        rw [dist_self]
        positivity
      exact (ENNReal.ofReal_le_ofReal hsq).trans (le_iSup₂_of_le p hdist le_rfl)
    have hexp_nn : 0 ≤ 2 * ((ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ) - (b_full.length : ℝ)) := by
      have hα_def : ctx.α = (ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ) := rfl
      linarith
    have hrpow_le : ((2 : ℝ) ^ (-(j : ℤ))) ^
        (2 * ((ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ) - (b_full.length : ℝ))) ≤ 1 :=
      Real.rpow_le_one ht_pos.le ht_le hexp_nn
    have hK_mul_le : K q * ((2 : ℝ) ^ (-(j : ℤ))) ^
        (2 * ((ctx.D + ctx.B_out - ctx.θ) / 2 - (m : ℝ) - (b_full.length : ℝ))) ≤ K q := by
      calc K q * ((2 : ℝ) ^ (-(j : ℤ))) ^ _ ≤ K q * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le (hK_nn q)
        _ = K q := mul_one _
    have hofReal : ENNReal.ofReal (∫ p, (g j p) ^ 2 ∂(ctx.Λ q)) ≤ ENNReal.ofReal (K q) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg2_int j)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hlint.trans (ENNReal.ofReal_le_ofReal hK_mul_le)
    exact (ENNReal.ofReal_le_ofReal_iff (hK_nn q)).mp hofReal
  have hsum_le : ∑ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q) ≤ ((ctx.jMax q : ℝ) + 1) * K q := by
    calc ∑ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q)
        ≤ ∑ _ ∈ s, K q := Finset.sum_le_sum hterm_le
      _ = (s.card : ℝ) * K q := by simp [nsmul_eq_mul]
      _ = ((ctx.jMax q : ℝ) + 1) * K q := by simp [s]
  calc ∫ p, (ctx.bandJ q b_full (φ q) p) ^ 2 ∂(ctx.Λ q)
      ≤ ((ctx.jMax q : ℝ) + 1) * ∑ j ∈ s, ∫ p, (g j p) ^ 2 ∂(ctx.Λ q) := hint_le
    _ ≤ ((ctx.jMax q : ℝ) + 1) * (((ctx.jMax q : ℝ) + 1) * K q) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = E2 q := by dsimp only [E2]; ring

private theorem setIntegral_sq_le_measure_mul_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {g : X → ℝ} (hg1 : Integrable (fun p ↦ |g p|) μ) (hg2 : Integrable (fun p ↦ (g p) ^ 2) μ) :
    (∫ p in S, |g p| ∂μ) ^ 2 ≤ (μ S).toReal * ∫ p, (g p) ^ 2 ∂μ := by
  have hA_nn : 0 ≤ (μ S).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hμS : μ S = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (μ S)).mp hA0.symm with h0 | htop
      · exact h0
      · exact (measure_ne_top μ S htop).elim
    rw [Measure.restrict_eq_zero.mpr hμS, integral_zero_measure, ← hA0]
    simp
  · let A : ℝ := (μ S).toReal
    let J : ℝ := ∫ p in S, |g p| ∂μ
    let t : ℝ := J / A
    have hpt : ∀ p ∈ S, 2 * t * |g p| - t ^ 2 ≤ (g p) ^ 2 := by
      intro p _
      have hsq : 0 ≤ (|g p| - t) ^ 2 := sq_nonneg _
      have hexp : (|g p| - t) ^ 2 = (g p) ^ 2 - (2 * t * |g p| - t ^ 2) := by
        rw [← sq_abs (g p)]
        ring
      linarith
    have hint1 : IntegrableOn (fun p ↦ 2 * t * |g p|) S μ := hg1.integrableOn.const_mul (2 * t)
    have hint2 : IntegrableOn (fun _ ↦ t ^ 2) S μ := (integrable_const (t ^ 2)).integrableOn
    have hle1 : ∫ p in S, (2 * t * |g p| - t ^ 2) ∂μ ≤ ∫ p in S, (g p) ^ 2 ∂μ :=
      setIntegral_mono_on (hint1.sub hint2) hg2.integrableOn hS hpt
    have hle2 : ∫ p in S, (g p) ^ 2 ∂μ ≤ ∫ p, (g p) ^ 2 ∂μ :=
      setIntegral_le_integral hg2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hlhs : ∫ p in S, (2 * t * |g p| - t ^ 2) ∂μ = J ^ 2 / A := by
      rw [integral_sub hint1 hint2, integral_const_mul, setIntegral_const, smul_eq_mul,
        measureReal_def]
      change 2 * (J / A) * J - A * (J / A) ^ 2 = J ^ 2 / A
      rw [eq_div_iff hA_pos.ne']
      calc (2 * (J / A) * J - A * (J / A) ^ 2) * A
          = 2 * ((J / A) * A) * J - ((J / A) * A) ^ 2 := by ring
        _ = 2 * J * J - J ^ 2 := by rw [div_mul_cancel₀ J hA_pos.ne']
        _ = J ^ 2 := by ring
    have hdiv : J ^ 2 / A ≤ ∫ p, (g p) ^ 2 ∂μ := by linarith
    have hmul : J ^ 2 ≤ (∫ p, (g p) ^ 2 ∂μ) * A := (div_le_iff₀ hA_pos).mp hdiv
    dsimp only [J, A] at hmul
    linarith

private theorem reverse_markov_l2 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} (hg_cont : Continuous g)
    (hg1 : Integrable (fun p ↦ |g p|) μ) (hg2 : Integrable (fun p ↦ (g p) ^ 2) μ) :
    MeasurableSet {p | (∫ x, |g x| ∂μ) / (2 * ((μ univ).toReal + 1)) ≤ |g p|} ∧
      (∀ p ∈ {p | (∫ x, |g x| ∂μ) / (2 * ((μ univ).toReal + 1)) ≤ |g p|},
        (∫ x, |g x| ∂μ) / (2 * ((μ univ).toReal + 1)) ≤ |g p|) ∧
      (((∫ x, |g x| ∂μ) / 2) ^ 2) / ((∫ x, (g x) ^ 2 ∂μ) + 1) ≤
        (μ {p | (∫ x, |g x| ∂μ) / (2 * ((μ univ).toReal + 1)) ≤ |g p|}).toReal := by
  let I : ℝ := ∫ x, |g x| ∂μ
  let τ : ℝ := I / (2 * ((μ univ).toReal + 1))
  let S : Set X := {p | τ ≤ |g p|}
  change MeasurableSet S ∧ (∀ p ∈ S, τ ≤ |g p|) ∧
    ((I / 2) ^ 2) / ((∫ x, (g x) ^ 2 ∂μ) + 1) ≤ (μ S).toReal
  have hS_meas : MeasurableSet S := hg_cont.abs.measurable measurableSet_Ici
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hM_nn : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
  have hτ_nn : 0 ≤ τ := div_nonneg hI_nn (by positivity)
  have hcompl_le : ∫ p in Sᶜ, |g p| ∂μ ≤ I / 2 := by
    have h1 : ∫ p in Sᶜ, |g p| ∂μ ≤ ∫ _ in Sᶜ, τ ∂μ :=
      setIntegral_mono_on hg1.integrableOn (integrable_const τ).integrableOn hS_meas.compl
        fun p hp ↦ le_of_not_ge hp
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at h1
    have h2 : (μ Sᶜ).toReal ≤ (μ univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
    have h3 : (μ Sᶜ).toReal * τ ≤ ((μ univ).toReal + 1) * τ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ_nn
    have h4 : ((μ univ).toReal + 1) * τ = I / 2 := by
      dsimp only [τ]
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      calc (((μ univ).toReal + 1) * (I / (2 * ((μ univ).toReal + 1)))) * 2
          = (2 * ((μ univ).toReal + 1)) * (I / (2 * ((μ univ).toReal + 1))) := by ring
        _ = I := mul_div_cancel₀ I (by positivity)
    linarith
  have hadd : ∫ p in S, |g p| ∂μ + ∫ p in Sᶜ, |g p| ∂μ = I :=
    integral_add_compl hS_meas hg1
  have hS_int_ge : I / 2 ≤ ∫ p in S, |g p| ∂μ := by linarith
  have hE2_nn : 0 ≤ ∫ p, (g p) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : (∫ p in S, |g p| ∂μ) ^ 2 ≤ (μ S).toReal * ∫ p, (g p) ^ 2 ∂μ :=
    setIntegral_sq_le_measure_mul_integral_sq μ hS_meas hg1 hg2
  have hI2_nn : 0 ≤ I / 2 := by positivity
  have hsq_le : (I / 2) ^ 2 ≤ (∫ p in S, |g p| ∂μ) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hS_int_ge hS_int_ge hI2_nn (hI2_nn.trans hS_int_ge)
  have hmul_le : (μ S).toReal * ∫ p, (g p) ^ 2 ∂μ ≤
      (μ S).toReal * ((∫ p, (g p) ^ 2 ∂μ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
  have hdiv : ((I / 2) ^ 2) / ((∫ p, (g p) ^ 2 ∂μ) + 1) ≤ (μ S).toReal := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨hS_meas, fun _ hp ↦ hp, hdiv⟩

private def MinorAt {m k : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (coord : Fin m) (h : ℕ) : Prop :=
  ∃ (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (φ : ℕ → E k → ℝ) (_ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
    (cols : Fin h ↪ Fin k)
    (φ_rows : ℕ → Fin (h + 1) → E k → ℝ)
    (_ : ∀ q d, Measurable (φ_rows q d) ∧ ∀ y, |φ_rows q d y| ≤ 1)
    (S : ℕ → Set (Mat k m × E m)) (_ : ∀ q, MeasurableSet (S q))
    (lb : ℕ → ℝ),
    let ctx' := ctx.subseq sub hsub
    IsInvSubpower ctx'.ℓ (fun q ↦ (ctx'.Λ q (S q)).toReal) ∧
    IsInvSubpower ctx'.ℓ lb ∧
    (∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |ctx'.bandJ q (coord :: b) (φ q) p| ∧
      lb q ≤ |(minorMatrix ctx' q b coord cols (φ_rows q) p).det|)

private theorem extract_base_minor_zero {m k i : ℕ} (ctx : Sec2Data m k)
    (hi1 : 1 ≤ i) (hiα : (i : ℝ) < ctx.α) (hfail : ¬ ctx.CutoffGain i) :
    ∃ (b : OutputMultiIndex m) (_ : b.length = i - 1) (coord : Fin m),
      MinorAt ctx b coord 0 := by
  have hfreq : ∀ n : ℕ, ∃ᶠ q in atTop,
      ∃ (b_full : OutputMultiIndex m) (φ : E k → ℝ),
        b_full.length = i ∧ Measurable φ ∧ (∀ y, |φ y| ≤ 1) ∧
        (ctx.ℓ q) ^ (1 / ((n : ℝ) + 1)) ≤ ∫ p, |ctx.bandJ q b_full φ p| ∂(ctx.Λ q) := by
    intro n
    have hnot_ev : ¬ ∀ᶠ q in atTop,
        ∀ (b_full : OutputMultiIndex m) (φ : E k → ℝ),
          b_full.length = i → Measurable φ → (∀ y, |φ y| ≤ 1) →
          ∫ p, |ctx.bandJ q b_full φ p| ∂(ctx.Λ q) ≤ (ctx.ℓ q) ^ (1 / ((n : ℝ) + 1)) :=
      fun hev ↦ hfail ⟨1 / ((n : ℝ) + 1), by positivity, hev⟩
    refine (Filter.not_eventually.mp hnot_ev).mono fun q hq ↦ ?_
    by_contra h_all
    apply hq
    intro b_full φ hb hφm hφb
    exact le_of_not_ge fun hge ↦ h_all ⟨b_full, φ, hb, hφm, hφb, hge⟩
  obtain ⟨rawSub, hraw_mono, hraw_spec⟩ := Filter.extraction_forall_of_frequently hfreq
  choose b_seq φ_seq hb_len hφ_meas hφ_bdd h_int_ge using hraw_spec
  have hsplit : ∀ l : OutputMultiIndex m, l.length = i →
      ∃ idx : Fin m × (Fin (i - 1) → Fin m), l = idx.1 :: List.ofFn idx.2 := by
    intro l hl
    cases l with
    | nil =>
      simp at hl
      omega
    | cons coord_n rest_n =>
      have hrest : rest_n.length = i - 1 := by
        simp at hl
        omega
      obtain ⟨f_n, rfl⟩ := list_eq_ofFn_of_length rest_n hrest
      exact ⟨(coord_n, f_n), rfl⟩
  choose idx_seq hidx_eq using fun n ↦ hsplit (b_seq n) (hb_len n)
  obtain ⟨⟨coord, f₀⟩, ψ, hψ_mono, hψ_eq⟩ := exists_const_subseq_of_finite idx_seq
  let b : OutputMultiIndex m := List.ofFn f₀
  have hb_len₀ : b.length = i - 1 := by simp [b]
  have hb_eq : ∀ q : ℕ, b_seq (ψ q) = coord :: b := by
    intro q
    rw [hidx_eq (ψ q), hψ_eq q]
  let sub₀ : ℕ → ℕ := rawSub ∘ ψ
  have hsub₀ : StrictMono sub₀ := hraw_mono.comp hψ_mono
  let ctx₀ := ctx.subseq sub₀ hsub₀
  let φ₀ : ℕ → E k → ℝ := fun q ↦ φ_seq (ψ q)
  have hφ₀ : ∀ q, Measurable (φ₀ q) ∧ ∀ y, |φ₀ q y| ≤ 1 :=
    fun q ↦ ⟨hφ_meas (ψ q), hφ_bdd (ψ q)⟩
  let I₀ : ℕ → ℝ := fun q ↦ ∫ p, |ctx₀.bandJ q (coord :: b) (φ₀ q) p| ∂(ctx₀.Λ q)
  have hI₀_inv : IsInvSubpower ctx₀.ℓ I₀ := by
    refine IsInvSubpower.of_le (isInvSubpower_rpow_inv_succ ctx₀.hℓ_pos)
      (Eventually.of_forall fun q ↦ ?_)
    have hexp : (ctx₀.ℓ q) ^ (1 / ((q : ℝ) + 1)) ≤ (ctx₀.ℓ q) ^ (1 / ((ψ q : ℝ) + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_ge (ctx₀.hℓ_pos q).1 (ctx₀.hℓ_pos q).2
      rw [one_div, one_div]
      exact inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hψ_mono.id_le q) 1)
    have hint := h_int_ge (ψ q)
    simp only [hb_eq q] at hint
    exact hexp.trans hint
  have h_len_full : ((coord :: b).length : ℝ) < ctx₀.α := by
    have h1 : (coord :: b).length = i := by
      simp only [List.length_cons, hb_len₀]
      omega
    rw [h1]
    exact hiα
  obtain ⟨E2, hE2_nn, hE2_sub, hE2_le⟩ :=
    bandJ_l2_subpower ctx₀ (coord :: b) h_len_full φ₀ hφ₀
  let lb₀ : ℕ → ℝ := fun q ↦ I₀ q / (2 * ((ctx₀.Λ q univ).toReal + 1))
  let S₀ : ℕ → Set (Mat k m × E m) :=
    fun q ↦ {p | lb₀ q ≤ |ctx₀.bandJ q (coord :: b) (φ₀ q) p|}
  have hRM : ∀ q, MeasurableSet (S₀ q) ∧
      (∀ p ∈ S₀ q, lb₀ q ≤ |ctx₀.bandJ q (coord :: b) (φ₀ q) p|) ∧
      ((I₀ q / 2) ^ 2) / ((∫ p, (ctx₀.bandJ q (coord :: b) (φ₀ q) p) ^ 2 ∂(ctx₀.Λ q)) + 1) ≤
        (ctx₀.Λ q (S₀ q)).toReal := by
    intro q
    haveI : IsFiniteMeasure (ctx₀.Λ q) := isFiniteMeasure_Λ ctx₀ q
    have hcont : Continuous (ctx₀.bandJ q (coord :: b) (φ₀ q)) :=
      continuous_bandJ ctx₀ q (coord :: b) (hφ₀ q).1 (hφ₀ q).2
    have hg1 : Integrable (fun p ↦ |ctx₀.bandJ q (coord :: b) (φ₀ q) p|) (ctx₀.Λ q) :=
      integrable_Λ_of_continuous ctx₀ q hcont.abs
    have hg2 : Integrable (fun p ↦ (ctx₀.bandJ q (coord :: b) (φ₀ q) p) ^ 2) (ctx₀.Λ q) :=
      integrable_Λ_of_continuous ctx₀ q (hcont.pow 2)
    exact reverse_markov_l2 (ctx₀.Λ q) hcont hg1 hg2
  have hM_sub : IsSubpower ctx₀.ℓ (fun q ↦ (ctx₀.Λ q univ).toReal + 1) := by
    have hprod : IsSubpower ctx₀.ℓ (fun q ↦ ctx₀.M_ν q * ctx₀.M_ξ q) :=
      IsSubpower.mul ctx₀.hℓ_pos
        (Eventually.of_forall fun q ↦ (ctx₀.h_nn q).2.2.2.2.2.1)
        (Eventually.of_forall fun q ↦ (ctx₀.h_nn q).2.2.2.1)
        ctx₀.h_sub.2.2.2.2.2.1 ctx₀.h_sub.2.2.2.1
    have hprod1 : IsSubpower ctx₀.ℓ (fun q ↦ ctx₀.M_ν q * ctx₀.M_ξ q + 1) :=
      IsSubpower.add ctx₀.hℓ_pos ctx₀.hℓ_zero hprod
        (IsSubpower.const ctx₀.hℓ_pos ctx₀.hℓ_zero 1)
    refine IsSubpower.mono hprod1 (Eventually.of_forall fun q ↦ ?_)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (Λ_univ_le ctx₀ q)
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (ctx₀.h_nn q).2.2.2.2.2.1 (ctx₀.h_nn q).2.2.2.1)] at hle
    linarith
  have hM_inv : IsInvSubpower ctx₀.ℓ (fun q ↦ ((ctx₀.Λ q univ).toReal + 1)⁻¹) :=
    isInvSubpower_inv_of_subpower ctx₀.hℓ_pos
      (Eventually.of_forall fun q ↦ by
        have hnn : 0 ≤ (ctx₀.Λ q univ).toReal := ENNReal.toReal_nonneg
        linarith)
      hM_sub
  have hlb₀_inv : IsInvSubpower ctx₀.ℓ lb₀ := by
    have h1 : IsInvSubpower ctx₀.ℓ
        (fun q ↦ (1 / 2 : ℝ) * (I₀ q * ((ctx₀.Λ q univ).toReal + 1)⁻¹)) :=
      IsInvSubpower.const_mul ctx₀.hℓ_pos ctx₀.hℓ_zero (by norm_num)
        (isInvSubpower_mul ctx₀.hℓ_pos hI₀_inv hM_inv)
    refine IsInvSubpower.of_le h1 (Eventually.of_forall fun q ↦ ?_)
    dsimp only [lb₀]
    have hD_pos : 0 < (ctx₀.Λ q univ).toReal + 1 := by
      have hnn : 0 ≤ (ctx₀.Λ q univ).toReal := ENNReal.toReal_nonneg
      linarith
    have heq : (1 / 2 : ℝ) * (I₀ q * ((ctx₀.Λ q univ).toReal + 1)⁻¹) =
        I₀ q / (2 * ((ctx₀.Λ q univ).toReal + 1)) := by
      rw [eq_div_iff (by positivity : 2 * ((ctx₀.Λ q univ).toReal + 1) ≠ 0)]
      calc ((1 / 2 : ℝ) * (I₀ q * ((ctx₀.Λ q univ).toReal + 1)⁻¹)) *
            (2 * ((ctx₀.Λ q univ).toReal + 1))
          = I₀ q * (((ctx₀.Λ q univ).toReal + 1) * ((ctx₀.Λ q univ).toReal + 1)⁻¹) := by ring
        _ = I₀ q := by rw [mul_inv_cancel₀ hD_pos.ne', mul_one]
    linarith
  have hE2_1_sub : IsSubpower ctx₀.ℓ (fun q ↦ E2 q + 1) :=
    IsSubpower.add ctx₀.hℓ_pos ctx₀.hℓ_zero hE2_sub
      (IsSubpower.const ctx₀.hℓ_pos ctx₀.hℓ_zero 1)
  have hE2_1_inv : IsInvSubpower ctx₀.ℓ (fun q ↦ (E2 q + 1)⁻¹) :=
    isInvSubpower_inv_of_subpower ctx₀.hℓ_pos
      (Eventually.of_forall fun q ↦ by have := hE2_nn q; linarith)
      hE2_1_sub
  have hS₀_mass : IsInvSubpower ctx₀.ℓ (fun q ↦ (ctx₀.Λ q (S₀ q)).toReal) := by
    have hI2 : IsInvSubpower ctx₀.ℓ (fun q ↦ I₀ q * I₀ q) :=
      isInvSubpower_mul ctx₀.hℓ_pos hI₀_inv hI₀_inv
    have hlow : IsInvSubpower ctx₀.ℓ (fun q ↦ (1 / 4 : ℝ) * ((I₀ q * I₀ q) * (E2 q + 1)⁻¹)) :=
      IsInvSubpower.const_mul ctx₀.hℓ_pos ctx₀.hℓ_zero (by norm_num)
        (isInvSubpower_mul ctx₀.hℓ_pos hI2 hE2_1_inv)
    refine IsInvSubpower.of_le hlow (Eventually.of_forall fun q ↦ ?_)
    let B : ℝ := (∫ p, (ctx₀.bandJ q (coord :: b) (φ₀ q) p) ^ 2 ∂(ctx₀.Λ q)) + 1
    have hB_pos : 0 < B := by
      have hint_nn : 0 ≤ ∫ p, (ctx₀.bandJ q (coord :: b) (φ₀ q) p) ^ 2 ∂(ctx₀.Λ q) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      dsimp only [B]
      linarith
    have hinv_le : (E2 q + 1)⁻¹ ≤ B⁻¹ :=
      inv_anti₀ hB_pos (by dsimp only [B]; linarith [hE2_le q])
    have hI_sq_nn : 0 ≤ (1 / 4 : ℝ) * (I₀ q * I₀ q) := by
      have hInn : 0 ≤ I₀ q := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    calc (1 / 4 : ℝ) * ((I₀ q * I₀ q) * (E2 q + 1)⁻¹)
        = ((1 / 4 : ℝ) * (I₀ q * I₀ q)) * (E2 q + 1)⁻¹ := by ring
      _ ≤ ((1 / 4 : ℝ) * (I₀ q * I₀ q)) * B⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le hI_sq_nn
      _ = ((I₀ q / 2) ^ 2) / B := by
          rw [eq_div_iff hB_pos.ne']
          calc (((1 / 4 : ℝ) * (I₀ q * I₀ q)) * B⁻¹) * B
              = ((I₀ q / 2) ^ 2) * (B * B⁻¹) := by ring
            _ = (I₀ q / 2) ^ 2 := by rw [mul_inv_cancel₀ hB_pos.ne', mul_one]
      _ ≤ (ctx₀.Λ q (S₀ q)).toReal := (hRM q).2.2
  let cols₀ : Fin 0 ↪ Fin k := ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩
  let φ_rows₀ : ℕ → Fin 1 → E k → ℝ := fun q _ ↦ φ₀ q
  have hφ_rows₀ : ∀ q d, Measurable (φ_rows₀ q d) ∧ ∀ y, |φ_rows₀ q d y| ≤ 1 :=
    fun q _ ↦ hφ₀ q
  have h_on_S₀ : ∀ᶠ q in atTop, ∀ p ∈ S₀ q,
      lb₀ q ≤ |ctx₀.bandJ q (coord :: b) (φ₀ q) p| ∧
      lb₀ q ≤ |(minorMatrix ctx₀ q b coord cols₀ (φ_rows₀ q) p).det| := by
    refine Eventually.of_forall fun q p hp ↦ ?_
    have h1 : lb₀ q ≤ |ctx₀.bandJ q (coord :: b) (φ₀ q) p| := (hRM q).2.1 p hp
    refine ⟨h1, ?_⟩
    rw [Matrix.det_fin_one]
    simpa [minorMatrix, φ_rows₀] using h1
  exact ⟨b, hb_len₀, coord, sub₀, hsub₀, φ₀, hφ₀, cols₀, φ_rows₀, hφ_rows₀,
    S₀, fun q ↦ (hRM q).1, lb₀, hS₀_mass, hlb₀_inv, h_on_S₀⟩

private def extendCols {h k : ℕ} (cols : Fin h ↪ Fin k) (col_e : Fin k)
    (hne : ∀ r : Fin h, cols r ≠ col_e) : Fin (h + 1) ↪ Fin k where
  toFun r := if hr : r.val < h then cols ⟨r.val, hr⟩ else col_e
  inj' r₁ r₂ heq := by
    dsimp only at heq
    by_cases hr₁ : r₁.val < h <;> by_cases hr₂ : r₂.val < h
    · simp only [hr₁, hr₂, ↓reduceDIte] at heq
      have h' := cols.injective heq
      exact Fin.ext (congrArg (fun x : Fin h ↦ x.val) h')
    · simp only [hr₁, hr₂, ↓reduceDIte] at heq
      exact (hne ⟨r₁.val, hr₁⟩ heq).elim
    · simp only [hr₁, hr₂, ↓reduceDIte] at heq
      exact (hne ⟨r₂.val, hr₂⟩ heq.symm).elim
    · have h1 := r₁.isLt
      have h2 := r₂.isLt
      exact Fin.ext (by omega)

private def extendRows {h k : ℕ} (φ_rows : Fin (h + 1) → E k → ℝ) (ψ : E k → ℝ) :
    Fin (h + 2) → E k → ℝ :=
  fun d ↦ if hd : d.val < h + 1 then φ_rows ⟨d.val, hd⟩ else ψ

private theorem minorMatrix_extend_eq_augMinorMatrix {m k h : ℕ}
    (ctx : Sec2Data m k) (q : ℕ) (b : OutputMultiIndex m) (coord : Fin m)
    (cols : Fin h ↪ Fin k) (φ_rows : Fin (h + 1) → E k → ℝ)
    (ψ : E k → ℝ) (col_e : Fin k) (hne : ∀ r : Fin h, cols r ≠ col_e)
    (p : Mat k m × E m) :
    minorMatrix ctx q b coord (extendCols cols col_e hne) (extendRows φ_rows ψ) p =
      augMinorMatrix ctx q b coord cols φ_rows ψ col_e p := by
  funext d c
  refine Fin.cases ?_ (fun r ↦ ?_) c
  · simp [minorMatrix, augMinorMatrix, extendRows]
  · dsimp only [minorMatrix, augMinorMatrix, extendRows]
    rw [Fin.cases_succ]
    have hc0 : ¬ ((r.succ : Fin (h + 2)).val = 0) := by simp
    rw [dif_neg hc0]
    by_cases hr : r.val < h
    · have hc1 : (r.succ : Fin (h + 2)).val - 1 < h := by simp [hr]
      rw [dif_pos hc1]
      have hext : extendCols cols col_e hne r = cols ⟨r.val, hr⟩ := dif_pos hr
      have hfin : (⟨(r.succ : Fin (h + 2)).val - 1, hc1⟩ : Fin h) = ⟨r.val, hr⟩ := by
        ext
        simp
      simp only [hext, hfin]
    · have hc1 : ¬ ((r.succ : Fin (h + 2)).val - 1 < h) := by simp [hr]
      rw [dif_neg hc1]
      have hext : extendCols cols col_e hne r = col_e := dif_neg hr
      simp only [hext]

private theorem exists_kappa_of_not_minorAt_succ {m k h : ℕ} (ctx : Sec2Data m k)
    (b : OutputMultiIndex m) (coord : Fin m)
    (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (φ : ℕ → E k → ℝ) (hφ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
    (cols : Fin h ↪ Fin k)
    (φ_rows : ℕ → Fin (h + 1) → E k → ℝ)
    (hφ_rows : ∀ q d, Measurable (φ_rows q d) ∧ ∀ y, |φ_rows q d y| ≤ 1)
    (S : ℕ → Set (Mat k m × E m)) (hS_meas : ∀ q, MeasurableSet (S q))
    (lb : ℕ → ℝ)
    (hlb : IsInvSubpower (ctx.subseq sub hsub).ℓ lb)
    (h_on_S : ∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |(ctx.subseq sub hsub).bandJ q (coord :: b) (φ q) p| ∧
      lb q ≤ |(minorMatrix (ctx.subseq sub hsub) q b coord cols (φ_rows q) p).det|)
    (hnot_succ : ¬ MinorAt ctx b coord (h + 1)) :
    let ctx' := ctx.subseq sub hsub
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ q in atTop,
      ∀ (ψ : E k → ℝ), Measurable ψ → (∀ y, |ψ y| ≤ 1) →
      ∀ (col_e : Fin k), (∀ r, cols r ≠ col_e) →
        ctx'.Λ q (S q ∩ {p | (ctx'.ℓ q) ^ κ ≤
          |(augMinorMatrix ctx' q b coord cols (φ_rows q) ψ col_e p).det|}) ≤
            ENNReal.ofReal ((ctx'.ℓ q) ^ κ) := by
  dsimp only
  let ctx' := ctx.subseq sub hsub
  by_contra h_no_κ
  have hfreq : ∀ n : ℕ, ∃ᶠ q in atTop,
      ∃ (ψ : E k → ℝ) (col_e : Fin k),
        Measurable ψ ∧ (∀ y, |ψ y| ≤ 1) ∧ (∀ r, cols r ≠ col_e) ∧
        ENNReal.ofReal ((ctx'.ℓ q) ^ (1 / ((n : ℝ) + 1))) ≤
          ctx'.Λ q (S q ∩ {p | (ctx'.ℓ q) ^ (1 / ((n : ℝ) + 1)) ≤
            |(augMinorMatrix ctx' q b coord cols (φ_rows q) ψ col_e p).det|}) := by
    intro n
    have hnot_ev : ¬ ∀ᶠ q in atTop,
        ∀ (ψ : E k → ℝ), Measurable ψ → (∀ y, |ψ y| ≤ 1) →
        ∀ (col_e : Fin k), (∀ r, cols r ≠ col_e) →
          ctx'.Λ q (S q ∩ {p | (ctx'.ℓ q) ^ (1 / ((n : ℝ) + 1)) ≤
            |(augMinorMatrix ctx' q b coord cols (φ_rows q) ψ col_e p).det|}) ≤
              ENNReal.ofReal ((ctx'.ℓ q) ^ (1 / ((n : ℝ) + 1))) :=
      fun hev ↦ h_no_κ ⟨1 / ((n : ℝ) + 1), by positivity, hev⟩
    refine (Filter.not_eventually.mp hnot_ev).mono fun q hq ↦ ?_
    by_contra h_all
    apply hq
    intro ψ hψm hψb col_e hcol
    exact le_of_not_ge fun hge ↦ h_all ⟨ψ, col_e, hψm, hψb, hcol, hge⟩
  obtain ⟨α, hα_mono, hα_spec⟩ := Filter.extraction_forall_of_frequently hfreq
  choose ψ_seq col_seq hψ_meas hψ_bdd hcol_ne hmass_ge using hα_spec
  obtain ⟨col_e, β, hβ_mono, hβ_eq⟩ := exists_const_subseq_of_finite col_seq
  have hcol_e_ne : ∀ r : Fin h, cols r ≠ col_e := by
    rw [← hβ_eq 0]
    exact hcol_ne (β 0)
  let γ : ℕ → ℕ := α ∘ β
  have hγ_mono : StrictMono γ := hα_mono.comp hβ_mono
  let sub_new : ℕ → ℕ := sub ∘ γ
  have hsub_new : StrictMono sub_new := hsub.comp hγ_mono
  let ctx_new := ctx.subseq sub_new hsub_new
  let φ_new : ℕ → E k → ℝ := fun t ↦ φ (γ t)
  have hφ_new : ∀ t, Measurable (φ_new t) ∧ ∀ y, |φ_new t y| ≤ 1 :=
    fun t ↦ hφ (γ t)
  let cols_new : Fin (h + 1) ↪ Fin k := extendCols cols col_e hcol_e_ne
  let φ_rows_new : ℕ → Fin (h + 2) → E k → ℝ :=
    fun t ↦ extendRows (φ_rows (γ t)) (ψ_seq (β t))
  have hφ_rows_new : ∀ t d, Measurable (φ_rows_new t d) ∧ ∀ y, |φ_rows_new t d y| ≤ 1 := by
    intro t d
    dsimp only [φ_rows_new, extendRows]
    split_ifs with hd
    · exact hφ_rows (γ t) ⟨d.val, hd⟩
    · exact ⟨hψ_meas (β t), hψ_bdd (β t)⟩
  let S_new : ℕ → Set (Mat k m × E m) := fun t ↦
    S (γ t) ∩ {p | (ctx'.ℓ (γ t)) ^ (1 / ((β t : ℝ) + 1)) ≤
      |(augMinorMatrix ctx' (γ t) b coord cols (φ_rows (γ t)) (ψ_seq (β t)) col_e p).det|}
  have hS_new_meas : ∀ t, MeasurableSet (S_new t) := by
    intro t
    refine (hS_meas (γ t)).inter ?_
    have hcont := continuous_augMinorMatrix_det ctx' (γ t) b coord cols (φ_rows (γ t))
      (hφ_rows (γ t)) (ψ_seq (β t)) (hψ_meas (β t)) (hψ_bdd (β t)) col_e
    exact hcont.abs.measurable measurableSet_Ici
  have h_rpow_mono : ∀ t,
      (ctx_new.ℓ t) ^ (1 / ((t : ℝ) + 1)) ≤ (ctx'.ℓ (γ t)) ^ (1 / ((β t : ℝ) + 1)) := by
    intro t
    have hℓ_eq : ctx'.ℓ (γ t) = ctx_new.ℓ t := rfl
    rw [hℓ_eq]
    apply Real.rpow_le_rpow_of_exponent_ge (ctx_new.hℓ_pos t).1 (ctx_new.hℓ_pos t).2
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hβ_mono.id_le t) 1)
  have hS_new_mass : IsInvSubpower ctx_new.ℓ (fun t ↦ (ctx_new.Λ t (S_new t)).toReal) := by
    refine IsInvSubpower.of_le (isInvSubpower_rpow_inv_succ ctx_new.hℓ_pos)
      (Eventually.of_forall fun t ↦ ?_)
    haveI : IsFiniteMeasure (ctx_new.Λ t) := isFiniteMeasure_Λ ctx_new t
    have hm := hmass_ge (β t)
    simp only [hβ_eq t] at hm
    have hm' : ENNReal.ofReal ((ctx'.ℓ (γ t)) ^ (1 / ((β t : ℝ) + 1))) ≤
        ctx_new.Λ t (S_new t) := hm
    have htoReal := ENNReal.toReal_mono (measure_ne_top (ctx_new.Λ t) (S_new t)) hm'
    have hnn : 0 ≤ (ctx'.ℓ (γ t)) ^ (1 / ((β t : ℝ) + 1)) :=
      Real.rpow_nonneg (ctx'.hℓ_pos (γ t)).1.le _
    rw [ENNReal.toReal_ofReal hnn] at htoReal
    exact (h_rpow_mono t).trans htoReal
  let lb_new : ℕ → ℝ := fun t ↦ min (lb (γ t)) ((ctx_new.ℓ t) ^ (1 / ((t : ℝ) + 1)))
  have hlb_new : IsInvSubpower ctx_new.ℓ lb_new := by
    have hlb_comp : IsInvSubpower ctx_new.ℓ (fun t ↦ lb (γ t)) :=
      isInvSubpower_comp_subseq hlb hγ_mono
    exact isInvSubpower_min hlb_comp (isInvSubpower_rpow_inv_succ ctx_new.hℓ_pos)
  have h_on_S_new : ∀ᶠ t in atTop, ∀ p ∈ S_new t,
      lb_new t ≤ |ctx_new.bandJ t (coord :: b) (φ_new t) p| ∧
      lb_new t ≤ |(minorMatrix ctx_new t b coord cols_new (φ_rows_new t) p).det| := by
    filter_upwards [hγ_mono.tendsto_atTop.eventually h_on_S] with t ht p hp
    refine ⟨?_, ?_⟩
    · have h1 : lb (γ t) ≤ |ctx'.bandJ (γ t) (coord :: b) (φ (γ t)) p| := (ht p hp.1).1
      exact (min_le_left _ _).trans h1
    · have h2 : (ctx'.ℓ (γ t)) ^ (1 / ((β t : ℝ) + 1)) ≤
          |(augMinorMatrix ctx' (γ t) b coord cols (φ_rows (γ t)) (ψ_seq (β t)) col_e p).det| :=
        hp.2
      have hmat : minorMatrix ctx_new t b coord cols_new (φ_rows_new t) p =
          augMinorMatrix ctx' (γ t) b coord cols (φ_rows (γ t)) (ψ_seq (β t)) col_e p :=
        minorMatrix_extend_eq_augMinorMatrix ctx' (γ t) b coord cols (φ_rows (γ t))
          (ψ_seq (β t)) col_e hcol_e_ne p
      rw [hmat]
      exact (min_le_right _ _).trans ((h_rpow_mono t).trans h2)
  exact hnot_succ ⟨sub_new, hsub_new, φ_new, hφ_new, cols_new, φ_rows_new, hφ_rows_new,
    S_new, hS_new_meas, lb_new, hS_new_mass, hlb_new, h_on_S_new⟩

/-- Maximal minor extraction for §2: if `CutoffGain ctx i` fails (`1 ≤ i < α`), pass to a
subsequence and fix `b`, `coord`, `φ`, maximal `h ≤ k`, `cols`, `φ_rows`, `κ > 0`, and `S`. -/
theorem sec2_extract_maximal_minor {m k i : ℕ} (ctx : Sec2Data m k)
    (hi1 : 1 ≤ i) (hiα : (i : ℝ) < ctx.α)
    (hfail : ¬ ctx.CutoffGain i) :
    ∃ (sub : ℕ → ℕ) (hsub : StrictMono sub)
      (b : OutputMultiIndex m) (_ : b.length = i - 1) (coord : Fin m)
      (φ : ℕ → E k → ℝ) (_ : ∀ q, Measurable (φ q) ∧ ∀ y, |φ q y| ≤ 1)
      (h : ℕ) (_ : h ≤ k) (cols : Fin h ↪ Fin k)
      (φ_rows : ℕ → Fin (h + 1) → E k → ℝ)
      (_ : ∀ q d, Measurable (φ_rows q d) ∧ ∀ y, |φ_rows q d y| ≤ 1)
      (κ : ℝ) (_ : 0 < κ)
      (S : ℕ → Set (Mat k m × E m)) (_ : ∀ q, MeasurableSet (S q))
      (lb : ℕ → ℝ),
      let ctx' := ctx.subseq sub hsub
      IsInvSubpower ctx'.ℓ (fun q ↦ (ctx'.Λ q (S q)).toReal) ∧
      IsInvSubpower ctx'.ℓ lb ∧
      (∀ᶠ q in atTop, ∀ p ∈ S q,
        lb q ≤ |ctx'.bandJ q (coord :: b) (φ q) p| ∧
        lb q ≤ |(minorMatrix ctx' q b coord cols (φ_rows q) p).det|) ∧
      (h < k → ∀ᶠ q in atTop, ∀ (ψ : E k → ℝ), Measurable ψ → (∀ y, |ψ y| ≤ 1) →
        ∀ (col_e : Fin k), (∀ r, cols r ≠ col_e) →
          ctx'.Λ q (S q ∩ {p | (ctx'.ℓ q) ^ κ ≤
            |(augMinorMatrix ctx' q b coord cols (φ_rows q) ψ col_e p).det|}) ≤
              ENNReal.ofReal ((ctx'.ℓ q) ^ κ)) := by
  classical
  obtain ⟨b, hb_len, coord, hMinor0⟩ := extract_base_minor_zero ctx hi1 hiα hfail
  let h : ℕ := Nat.findGreatest (MinorAt ctx b coord) k
  have hh_le : h ≤ k := Nat.findGreatest_le k
  have hh_spec : MinorAt ctx b coord h := Nat.findGreatest_spec (Nat.zero_le k) hMinor0
  obtain ⟨sub, hsub, φ, hφ, cols, φ_rows, hφ_rows, S, hS_meas, lb, hS_mass, hlb, h_on_S⟩ :=
    hh_spec
  by_cases hh_lt : h < k
  · have hnot_succ : ¬ MinorAt ctx b coord (h + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self h) hh_lt
    obtain ⟨κ, hκ_pos, hκ_bound⟩ :=
      exists_kappa_of_not_minorAt_succ ctx b coord sub hsub φ hφ cols φ_rows hφ_rows
        S hS_meas lb hlb h_on_S hnot_succ
    exact ⟨sub, hsub, b, hb_len, coord, φ, hφ, h, hh_le, cols, φ_rows, hφ_rows,
      κ, hκ_pos, S, hS_meas, lb, hS_mass, hlb, h_on_S, fun _ ↦ hκ_bound⟩
  · exact ⟨sub, hsub, b, hb_len, coord, φ, hφ, h, hh_le, cols, φ_rows, hφ_rows,
      1, zero_lt_one, S, hS_meas, lb, hS_mass, hlb, h_on_S, fun hlt ↦ (hh_lt hlt).elim⟩

end SparseCovers
