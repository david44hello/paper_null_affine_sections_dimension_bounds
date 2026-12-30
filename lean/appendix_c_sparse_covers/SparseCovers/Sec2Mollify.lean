-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec2Moments

/-!
# Section 2: Mollified projection bound (`Sec2Mollify`, Lemma 2.1)

Derives `(2.1)` (`lemma_2_1`) from `cutoffGain_all` by subtracting the degree-`d` Taylor
polynomial (`d = ⌊β'⌋` for a noninteger `β' ∈ (β, α)`) inside the convolution with `ψ_r`,
estimating the three band ranges `t ≥ r`, `ℓᵃ ≤ t < r`, and `t < ℓᵃ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

set_option maxHeartbeats 1200000

namespace MollifyAux

variable {m k : ℕ}

private def scale (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private lemma scale_le_one (j : ℕ) : scale j ≤ 1 := by
  unfold scale
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private lemma scale_anti : Antitone scale := by
  intro i j hij
  unfold scale
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) |>.trans_eq (by simp [one_div])
    |>.trans' (by simp [one_div])

private lemma scale_pow (j : ℕ) :
    scale j = ((2 : ℝ)⁻¹) ^ j := by
  simp [scale, zpow_neg, inv_pow]

private lemma summable_scale {e : ℝ} (he : 0 < e) :
    Summable (fun j : ℕ ↦ scale j ^ e) := by
  have hbase : 0 < (2 : ℝ)⁻¹ := by norm_num
  have hlt : ((2 : ℝ)⁻¹) ^ e < 1 :=
    Real.rpow_lt_one hbase.le (by norm_num) he
  have hs := summable_geometric_of_lt_one
    (Real.rpow_nonneg hbase.le e) hlt
  refine hs.congr fun j ↦ ?_
  rw [scale_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase.le, ← Real.rpow_mul hbase.le, mul_comm]

private def geom (e : ℝ) : ℝ := ∑' j : ℕ, scale j ^ e

private lemma geom_nn (e : ℝ) : 0 ≤ geom e :=
  tsum_nonneg fun j ↦ Real.rpow_nonneg (scale_pos j).le _

private lemma sum_scale_le {e : ℝ} (he : 0 < e) (s : Finset ℕ) :
    ∑ j ∈ s, scale j ^ e ≤ geom e :=
  (summable_scale he).sum_le_tsum s
    (fun j _ ↦ Real.rpow_nonneg (scale_pos j).le _)

private lemma split_power {t r α β x : ℝ} (ht : 0 < t)
    (h : t ^ (β - x) ≤ r ^ (β - x)) :
    t ^ (α - x) ≤ r ^ (β - x) * t ^ (α - β) := by
  calc
    t ^ (α - x) = t ^ (β - x) * t ^ (α - β) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le _)

private lemma split_coarse {α β x : ℝ} {j n : ℕ}
    (hjn : j ≤ n) (hx : β ≤ x) :
    scale j ^ (α - x) ≤ scale n ^ (β - x) * scale j ^ (α - β) :=
  split_power (scale_pos j)
    (Real.rpow_le_rpow_of_nonpos (scale_pos n) (scale_anti hjn)
      (sub_nonpos.mpr hx))

private lemma split_medium {α β x : ℝ} {j n : ℕ}
    (hnj : n ≤ j) (hx : x ≤ β) :
    scale j ^ (α - x) ≤ scale n ^ (β - x) * scale j ^ (α - β) :=
  split_power (scale_pos j)
    (Real.rpow_le_rpow (scale_pos j).le (scale_anti hnj)
      (sub_nonneg.mpr hx))

private lemma split_fine {l a a' α₀ β : ℝ} {j n : ℕ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hα₀ : 0 < α₀) (hβ : 0 < β)
    (ha' : a' * β ≤ a * (α₀ / 2))
    (hr : l ^ a' ≤ scale n) (hj : scale j < l ^ a) :
    scale j ^ α₀ ≤ scale n ^ β * scale j ^ (α₀ / 2) := by
  have h : scale j ^ (α₀ / 2) ≤ scale n ^ β := by
    calc
      scale j ^ (α₀ / 2) ≤ (l ^ a) ^ (α₀ / 2) :=
        Real.rpow_le_rpow (scale_pos j).le hj.le (by positivity)
      _ = l ^ (a * (α₀ / 2)) := (Real.rpow_mul hl.le _ _).symm
      _ ≤ l ^ (a' * β) := Real.rpow_le_rpow_of_exponent_ge hl hl1 ha'
      _ = (l ^ a') ^ β := Real.rpow_mul hl.le _ _
      _ ≤ scale n ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg hl.le _) hr hβ.le
  calc
    scale j ^ α₀ = scale j ^ (α₀ / 2) * scale j ^ (α₀ / 2) := by
      rw [← Real.rpow_add (scale_pos j)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h
      (Real.rpow_nonneg (scale_pos j).le _)

private structure Fee (ctx : Sec2Data m k) where
  val : ℕ → ℝ
  nn : ∀ q, 0 ≤ val q
  sub : IsSubpower ctx.ℓ val

private def fixed (ctx : Sec2Data m k) (c : ℝ) (hc : 0 ≤ c) : Fee ctx where
  val := fun _ ↦ c
  nn := fun _ ↦ hc
  sub := IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero c

private def plus {ctx : Sec2Data m k} (F G : Fee ctx) : Fee ctx where
  val := fun q ↦ F.val q + G.val q
  nn := fun q ↦ add_nonneg (F.nn q) (G.nn q)
  sub := IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero F.sub G.sub

private def times {ctx : Sec2Data m k} (F G : Fee ctx) : Fee ctx where
  val := fun q ↦ F.val q * G.val q
  nn := fun q ↦ mul_nonneg (F.nn q) (G.nn q)
  sub := IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall F.nn) (Eventually.of_forall G.nn) F.sub G.sub

private def geometricFee (ctx : Sec2Data m k) (e : ℝ) : Fee ctx :=
  fixed ctx (geom e) (geom_nn e)

private def massMu (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.M_μ, fun q ↦ (ctx.h_nn q).1, ctx.h_sub.1⟩

private def massXi (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.M_ξ, fun q ↦ (ctx.h_nn q).2.2.2.1, ctx.h_sub.2.2.2.1⟩

private def massNu (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.M_ν, fun q ↦ (ctx.h_nn q).2.2.2.2.2.1, ctx.h_sub.2.2.2.2.2.1⟩

private def boundMu (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.C_μ, fun q ↦ (ctx.h_nn q).2.2.1, ctx.h_sub.2.2.1⟩

private def boundMuZero (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.C_μ0, fun q ↦ (ctx.h_nn q).2.1, ctx.h_sub.2.1⟩

private def boundXi (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.C_ξ, fun q ↦ (ctx.h_nn q).2.2.2.2.1, ctx.h_sub.2.2.2.2.1⟩

private def boundNu (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.C_ν, fun q ↦ (ctx.h_nn q).2.2.2.2.2.2.2, ctx.h_sub.2.2.2.2.2.2.2⟩

private def boundNuZero (ctx : Sec2Data m k) : Fee ctx :=
  ⟨ctx.C_ν0, fun q ↦ (ctx.h_nn q).2.2.2.2.2.2.1, ctx.h_sub.2.2.2.2.2.2.1⟩

private def squareFee {ctx : Sec2Data m k} (U V : Fee ctx)
    (C : ℝ) (hC : 0 < C) : Fee ctx :=
  times (times (times (fixed ctx C hC.le)
    (times (plus U (massMu ctx)) (plus U (massMu ctx))))
    (plus V (massNu ctx))) (plus (boundXi ctx) (massXi ctx))

private lemma squareFee_val {ctx : Sec2Data m k} (U V : Fee ctx)
    (C : ℝ) (hC : 0 < C) (q : ℕ) :
    (squareFee U V C hC).val q =
      C * (U.val q + ctx.M_μ q) ^ 2 * (V.val q + ctx.M_ν q) *
        (ctx.C_ξ q + ctx.M_ξ q) := by
  simp [squareFee, times, plus, fixed, massMu, massXi, massNu, boundXi, sq]

private def totalMass (ctx : Sec2Data m k) : Fee ctx :=
  times (massNu ctx) (massXi ctx)

private lemma mu_finite (ctx : Sec2Data m k) (q : ℕ) :
    IsFiniteMeasure (ctx.μ q) :=
  ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩

private lemma output_mass (ctx : Sec2Data m k) (q : ℕ) :
    ctx.Λ q univ ≤ ENNReal.ofReal ((totalMass ctx).val q) := by
  let f : Mat k m → Measure (Mat k m × E m) :=
    fun A ↦ (ctx.ν q A).map (Prod.mk A)
  change (ctx.ξ q).bind f univ ≤ ENNReal.ofReal (ctx.M_ν q * ctx.M_ξ q)
  by_cases hf : AEMeasurable f (ctx.ξ q)
  · rw [Measure.bind_apply MeasurableSet.univ hf]
    calc
      ∫⁻ A, f A univ ∂(ctx.ξ q) ≤
          ∫⁻ _ : Mat k m, ENNReal.ofReal (ctx.M_ν q) ∂(ctx.ξ q) := by
        apply lintegral_mono_ae
        filter_upwards [(ctx.h_supp q).2.2.2.2.2] with A hA
        dsimp [f]
        rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
        exact hA.2
      _ ≤ _ := by
        have hn : 0 ≤ ctx.M_ν q := (massNu ctx).nn q
        rw [lintegral_const, ENNReal.ofReal_mul hn]
        gcongr
        exact (ctx.h_supp q).2.2.2.1
  · classical
    let s : Set (Mat k m) :=
      {A | ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q)}
    have hs : MeasurableSet s :=
      measurableSet_le ((ctx.ν q).measurable_coe MeasurableSet.univ)
        measurable_const
    let ν : ProbabilityTheory.Kernel (Mat k m) (E m) :=
      ⟨s.indicator (fun A ↦ ctx.ν q A), (ctx.ν q).measurable.indicator hs⟩
    letI : ProbabilityTheory.IsFiniteKernel ν := by
      refine ⟨ENNReal.ofReal (ctx.M_ν q), ENNReal.ofReal_lt_top, fun A ↦ ?_⟩
      change (s.indicator (fun A ↦ ctx.ν q A) A) univ ≤ _
      by_cases hA : A ∈ s
      · rw [Set.indicator_of_mem hA]
        exact hA
      · simp [Set.indicator_of_notMem hA]
    have hm : Measurable (fun A ↦ (ν A).map (Prod.mk A)) := by
      refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
      have he : (fun A ↦ (ν A).map (Prod.mk A) t) =
          fun A ↦ ∫⁻ u, t.indicator 1 (A, u) ∂(ν A) := by
        funext A
        rw [Measure.map_apply measurable_prodMk_left ht,
          ← lintegral_indicator_one (measurable_prodMk_left ht)]
        rfl
      rw [he]
      exact (measurable_const.indicator ht).lintegral_kernel_prod_right'
    exfalso
    apply hf
    refine hm.aemeasurable.congr ?_
    filter_upwards [(ctx.h_supp q).2.2.2.2.2] with A hA
    have hmem : A ∈ s := hA.2
    have he : ν A = ctx.ν q A := Set.indicator_of_mem hmem _
    change (ν A).map (Prod.mk A) = (ctx.ν q A).map (Prod.mk A)
    rw [he]

private lemma output_finite (ctx : Sec2Data m k) (q : ℕ) :
    IsFiniteMeasure (ctx.Λ q) :=
  ⟨lt_of_le_of_lt (output_mass ctx q) ENNReal.ofReal_lt_top⟩

private lemma output_mass_real (ctx : Sec2Data m k) (q : ℕ) :
    (ctx.Λ q univ).toReal ≤ (totalMass ctx).val q := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (output_mass ctx q)
  simpa [ENNReal.toReal_ofReal ((totalMass ctx).nn q)] using h

private def Est {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (C : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C

section Estimates

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : X → ℝ} {C D : ℝ}

private lemma est_weaken (h : Est μ f C) (hle : C ≤ D) :
    Est μ f D :=
  ⟨h.1, h.2.trans hle⟩

private lemma est_mono (h : Est μ g C) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) :
    Est μ f C := by
  have hi : Integrable f μ := h.1.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
      exact hle x)
  exact ⟨hi, (integral_mono hi h.1 hle).trans h.2⟩

private lemma est_add (hf : Est μ f C) (hg : Est μ g D) :
    Est μ (fun x ↦ f x + g x) (C + D) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

private lemma est_mul {c : ℝ} (hc : 0 ≤ c) (hf : Est μ f C) :
    Est μ (fun x ↦ c * f x) (c * C) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 hc

private lemma finite_integral {ι : Type*} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ ∧
      (∫ x, ∑ i ∈ s, F i x ∂μ) = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := hF i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨hi'.add hs.1, by rw [integral_add hi' hs.1, hs.2]⟩

private lemma est_sum {ι : Type*} (s : Finset ι)
    (F : ι → X → ℝ) (K : ι → ℝ)
    (hF : ∀ i ∈ s, Est μ (F i) (K i)) :
    Est μ (fun x ↦ ∑ i ∈ s, F i x) (∑ i ∈ s, K i) := by
  have h := finite_integral s F (fun i hi ↦ (hF i hi).1)
  exact ⟨h.1, h.2.le.trans (Finset.sum_le_sum fun i hi ↦ (hF i hi).2)⟩

private lemma est_abs_integrable (hf : Measurable f)
    (h : Est μ (fun x ↦ |f x|) C) :
    Integrable f μ := by
  exact h.1.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp)

private lemma est_from_square [IsFiniteMeasure μ] (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {B M : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hM : (μ univ).toReal ≤ M)
    (hs : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (C * B ^ 2)) :
    Est μ f ((M + C) * B) := by
  have hn2 : ∀ᵐ x ∂μ, 0 ≤ f x ^ 2 :=
    Eventually.of_forall fun x ↦ sq_nonneg _
  have hi2 : Integrable (fun x ↦ f x ^ 2) μ := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal hn2).2
      (lt_of_le_of_lt hs ENNReal.ofReal_lt_top)
  have hb2 : (∫ x, f x ^ 2 ∂μ) ≤ C * B ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg B)),
      ofReal_integral_eq_lintegral_ofReal hi2 hn2]
    exact hs
  have hdom : ∀ x, f x ≤ B + B⁻¹ * f x ^ 2 := by
    intro x
    apply (mul_le_mul_iff_right₀ hB).mp
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    nlinarith [sq_nonneg (B - f x), sq_nonneg (f x)]
  have hm : Est μ (fun _ ↦ B) (M * B) := by
    refine ⟨integrable_const B, ?_⟩
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hM hB.le
  have hs' : Est μ (fun x ↦ f x ^ 2) (C * B ^ 2) := ⟨hi2, hb2⟩
  apply est_weaken (est_mono (est_add hm (est_mul (inv_nonneg.mpr hB.le) hs'))
    hf hn hdom)
  field_simp
  <;> nlinarith

end Estimates

private def band (ctx : Sec2Data m k) (q j : ℕ) :
    Mat k m × E m → ℝ :=
  dyadicBand ctx.part j (ctx.μ q) (fun _ ↦ 1)

private def jet (ctx : Sec2Data m k) (q : ℕ) (b : OutputMultiIndex m)
    (j : ℕ) : Mat k m × E m → ℝ :=
  iterPartialU b (band ctx q j)

private def block (ctx : Sec2Data m k) (q : ℕ) (b : OutputMultiIndex m)
    (n : ℕ) (p : Mat k m × E m) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), jet ctx q b j p

private def mollBand (ctx : Sec2Data m k) (ψ : E m → ℝ)
    (q : ℕ) (r : ℝ) (j : ℕ) (p : Mat k m × E m) : ℝ :=
  ∫ v : E m, dilate m ψ r v * band ctx q j (p.1, p.2 - v)

private lemma band_smooth (ctx : Sec2Data m k) (q j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (band ctx q j) := by
  letI := mu_finite ctx q
  exact contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q)
    (ctx.h_supp q).1 measurable_const ⟨1, fun _ ↦ by simp⟩

private def atTuple {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (v : Fin n → X) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) ℝ →L[ℝ] ℝ := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine L.mkContinuous (∏ i, ‖v i‖) ?_
  intro A
  change ‖A v‖ ≤ (∏ i, ‖v i‖) * ‖A‖
  rw [mul_comm]
  exact A.le_opNorm v

private lemma jet_repr {f : Mat k m × E m → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (b : OutputMultiIndex m) :
    ∃ v : Fin b.length → Mat k m × E m, (∀ i, ‖v i‖ = 1) ∧
      iterPartialU b f = fun p ↦ iteratedFDeriv ℝ b.length f p v := by
  induction b with
  | nil =>
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · funext p
      rfl
  | cons i b ih =>
    obtain ⟨v, hv, he⟩ := ih
    let e : E m := EuclideanSpace.single i (1 : ℝ)
    let w : Mat k m × E m := (0, e)
    let u : Fin (b.length + 1) → Mat k m × E m := Fin.cons w v
    refine ⟨u, ?_, ?_⟩
    · change ∀ s : Fin (b.length + 1), ‖u s‖ = 1
      intro s
      refine Fin.cases ?_ (fun t ↦ ?_) s
      · simp [u, w, e, Prod.norm_def]
      · simpa [u] using hv t
    · funext p
      let J : E m →L[ℝ] Mat k m × E m :=
        (0 : E m →L[ℝ] Mat k m).prod (ContinuousLinearMap.id ℝ (E m))
      have hJ : HasFDerivAt (fun z : E m ↦ (p.1, z)) J p.2 := by
        have hj : (fun z : E m ↦ (p.1, z)) =
            (fun z ↦ (p.1, (0 : E m)) + J z) := by
          funext z
          apply Prod.ext <;> simp [J]
        rw [hj]
        exact J.hasFDerivAt.const_add _
      have hG : Differentiable ℝ (iteratedFDeriv ℝ b.length f) :=
        hf.differentiable_iteratedFDeriv (by simp)
      have hcomp := (atTuple v).hasFDerivAt.comp p.2
        ((hG (p.1, p.2)).hasFDerivAt.comp p.2 hJ)
      rw [iterPartialU, he]
      change fderiv ℝ ((atTuple v) ∘ (iteratedFDeriv ℝ b.length f) ∘
        (fun z : E m ↦ (p.1, z))) p.2 e =
          iteratedFDeriv ℝ (b.length + 1) f p u
      rw [hcomp.fderiv, iteratedFDeriv_succ_apply_left]
      simp only [u, Fin.cons_zero, Fin.tail_cons] <;> rfl

private lemma jet_calculus {f : Mat k m × E m → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (b : OutputMultiIndex m) :
    Differentiable ℝ (iterPartialU b f) ∧
      ∀ p, |iterPartialU b f p| ≤ ‖iteratedFDeriv ℝ b.length f p‖ := by
  obtain ⟨v, hv, he⟩ := jet_repr hf b
  rw [he]
  constructor
  · have hG : Differentiable ℝ (iteratedFDeriv ℝ b.length f) :=
      hf.differentiable_iteratedFDeriv (by simp)
    exact (atTuple v).differentiable.comp hG
  · intro p
    simpa only [Real.norm_eq_abs, hv, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ b.length f p).le_opNorm v

private lemma jet_diff (ctx : Sec2Data m k) (q j : ℕ)
    (b : OutputMultiIndex m) :
    Differentiable ℝ (jet ctx q b j) :=
  (jet_calculus (band_smooth ctx q j) b).1

private lemma block_continuous (ctx : Sec2Data m k) (q n : ℕ)
    (b : OutputMultiIndex m) :
    Continuous (block ctx q b n) := by
  unfold block
  exact continuous_finsetSum _ fun j _ ↦ (jet_diff ctx q j b).continuous

private lemma block_partial (ctx : Sec2Data m k) (q n : ℕ)
    (b : OutputMultiIndex m) (i : Fin m) :
    partialU i (block ctx q b n) = block ctx q (i :: b) n := by
  funext p
  let F : ℕ → E m → ℝ := fun j u ↦ jet ctx q b j (p.1, u)
  have hs : Differentiable ℝ (fun u : E m ↦ (p.1, u)) := by
    fun_prop
  have hF : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℝ (F j) p.2 :=
    fun j _ ↦ ((jet_diff ctx q j b).comp hs) p.2
  change fderiv ℝ (fun u ↦ ∑ j ∈ Finset.range (n + 1), F j u) p.2
      (EuclideanSpace.single i (1 : ℝ)) =
    ∑ j ∈ Finset.range (n + 1), fderiv ℝ (F j) p.2
      (EuclideanSpace.single i (1 : ℝ))
  rw [fderiv_fun_sum hF]
  let ev : (E m →L[ℝ] ℝ) →+ ℝ :=
    { toFun := fun D ↦ D (EuclideanSpace.single i (1 : ℝ))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum ev (fun j ↦ fderiv ℝ (F j) p.2) (Finset.range (n + 1))

private def shift (R : ℝ) (f : Mat k m × E m → ℝ)
    (p : Mat k m × E m) : ℝ :=
  ⨆ v : Metric.closedBall (0 : E m) R, |f (p.1, p.2 + v.1)|

private lemma shift_max {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Continuous f) (p : Mat k m × E m) :
    ∃ v : E m, ‖v‖ ≤ R ∧ shift R f p = |f (p.1, p.2 + v)| ∧
      ∀ w : E m, ‖w‖ ≤ R → |f (p.1, p.2 + w)| ≤ shift R f p := by
  let s := Metric.closedBall (0 : E m) R
  let g : E m → ℝ := fun v ↦ |f (p.1, p.2 + v)|
  have hg : Continuous g :=
    (hf.comp (continuous_const.prodMk (continuous_const.add continuous_id))).abs
  have hs : IsCompact s := isCompact_closedBall _ _
  have hz : (0 : E m) ∈ s := by simpa [s] using hR
  haveI : Nonempty s := ⟨⟨0, hz⟩⟩
  obtain ⟨v, hv, hmax⟩ := hs.exists_isMaxOn ⟨0, hz⟩ hg.continuousOn
  have hu : ∀ w : s, g w.1 ≤ g v := fun w ↦ hmax w.2
  have hb : BddAbove (Set.range fun w : s ↦ g w.1) := by
    refine ⟨g v, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hu w
  have he : shift R f p = g v := by
    exact le_antisymm (ciSup_le hu) (le_ciSup hb (⟨v, hv⟩ : s))
  refine ⟨v, by simpa [s, Metric.mem_closedBall] using hv, he, ?_⟩
  intro w hw
  have hw' : w ∈ s := by simpa [s, Metric.mem_closedBall] using hw
  exact le_ciSup hb (⟨w, hw'⟩ : s)

private lemma le_shift {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Continuous f)
    (p : Mat k m × E m) (v : E m) (hv : ‖v‖ ≤ R) :
    |f (p.1, p.2 + v)| ≤ shift R f p := by
  obtain ⟨_, _, _, h⟩ := shift_max hR hf p
  exact h v hv

private lemma center_le_shift {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Continuous f)
    (p : Mat k m × E m) :
    |f p| ≤ shift R f p := by
  simpa using le_shift hR hf p 0 (by simpa using hR)

private lemma shift_nn {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Continuous f)
    (p : Mat k m × E m) :
    0 ≤ shift R f p :=
  (abs_nonneg _).trans (center_le_shift hR hf p)

private lemma shift_measurable {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Continuous f) :
    Measurable (shift R f) := by
  apply measurable_of_Ioi
  intro a
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨v, hv, he, _⟩ := shift_max hR hf p
  have hp' : a < |f (p.1, p.2 + v)| := by
    change a < shift R f p at hp
    rwa [← he]
  have hc : Continuous (fun z : Mat k m × E m ↦ |f (z.1, z.2 + v)|) :=
    (hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).abs
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp')] with z hz
  exact lt_of_lt_of_le hz (le_shift hR hf z v hv)

private lemma shift_mvt {R : ℝ} (hR : 0 ≤ R)
    {f : Mat k m × E m → ℝ} (hf : Differentiable ℝ f)
    (hp : ∀ i, Continuous (partialU i f)) (p : Mat k m × E m) :
    shift R f p ≤ |f p| + R * ∑ i : Fin m, shift R (partialU i f) p := by
  obtain ⟨v, hv, hmax, _⟩ := shift_max hR hf.continuous p
  let g : E m → ℝ := fun u ↦ f (p.1, u)
  have hg : Differentiable ℝ g := by
    have hs : Differentiable ℝ (fun u : E m ↦ (p.1, u)) := by
      fun_prop
    exact hf.comp hs
  let z : ℝ → E m := fun t ↦ p.2 + t • v
  have hz : ∀ t, HasDerivAt z v t := by
    intro t
    simpa [z] using (((hasDerivAt_id' t).smul_const v).const_add p.2)
  have hD : ∀ t, HasDerivAt (g ∘ z) (fderiv ℝ g (z t) v) t :=
    fun t ↦ (hg (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
  have hd : Differentiable ℝ (g ∘ z) :=
    fun t ↦ (hD t).differentiableAt
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope (g ∘ z)
    (zero_lt_one : (0 : ℝ) < 1) hd.continuous.continuousOn hd.differentiableOn
  rw [(hD t).deriv] at ht'
  let D := fderiv ℝ g (z t)
  have hdiff : f (p.1, p.2 + v) - f p = D v := by
    simpa [D, Function.comp_apply, z, g] using ht'.symm
  have hzv : ‖t • v‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans hv
  have hcoord : ∀ i : Fin m, |v i| ≤ R := by
    intro i
    have hsq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [← Real.norm_eq_abs]
    exact (le_of_sq_le_sq hsq (norm_nonneg v)).trans hv
  have hvsum : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have hlin : D v = ∑ i : Fin m, v i * partialU i f (p.1, z t) := by
    calc
      D v = D (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) :=
        congrArg D hvsum.symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul] <;> rfl
  rw [hmax]
  calc
    |f (p.1, p.2 + v)| = |f p + D v| := by
      rw [← hdiff]
      congr 1
      ring
    _ ≤ |f p| + |D v| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [hlin, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hcoord i) (le_shift hR (hp i) p (t • v) hzv)
        (abs_nonneg _) hR

private lemma block_shift_mvt (ctx : Sec2Data m k) (q n : ℕ)
    (b : OutputMultiIndex m) {R : ℝ} (hR : 0 ≤ R)
    (p : Mat k m × E m) :
    shift R (block ctx q b n) p ≤ |block ctx q b n p| +
      R * ∑ i : Fin m, shift R (block ctx q (i :: b) n) p := by
  have hd : Differentiable ℝ (block ctx q b n) := by
    unfold block
    exact Differentiable.fun_sum fun j _ ↦ jet_diff ctx q j b
  have hp : ∀ i, Continuous (partialU i (block ctx q b n)) := by
    intro i
    rw [block_partial]
    exact block_continuous ctx q n _
  simpa only [block_partial] using shift_mvt hR hd hp p

private lemma mollBand_measurable (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) (q : ℕ) (r : ℝ) (j : ℕ) :
    Measurable (mollBand ctx ψ q r j) := by
  have hd : Continuous (dilate m ψ r) := by
    unfold dilate
    have hs : Continuous (fun v : E m ↦ r⁻¹ • v) := by fun_prop
    exact continuous_const.mul (hψ.1.continuous.comp hs)
  have hc : Continuous (fun z : (Mat k m × E m) × E m ↦
      dilate m ψ r z.2 * band ctx q j (z.1.1, z.1.2 - z.2)) :=
    (hd.comp continuous_snd).mul ((band_smooth ctx q j).continuous.comp
      ((continuous_fst.fst).prodMk (continuous_fst.snd.sub continuous_snd)))
  unfold mollBand
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

open MeasureTheory.Measure in
private lemma dilation_mass {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {r : ℝ} (hr : 0 < r) :
    (∫ v, dilate m ψ r v) = 1 := by
  unfold dilate
  rw [integral_const_mul, integral_comp_inv_smul_of_nonneg]
  · simp [hψ.2.2.2, smul_eq_mul, Real.rpow_neg hr.le,
      Real.rpow_natCast, hr.ne', inv_mul_cancel₀ (pow_ne_zero m hr.ne')]
  · exact hr.le

private lemma dilation_integrable {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {r : ℝ} (hr : 0 < r) :
    Integrable (dilate m ψ r) := by
  by_contra h
  have he := dilation_mass hψ hr
  rw [integral_undef h] at he
  norm_num at he

private lemma dilation_nn {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {r : ℝ} (hr : 0 < r) (v : E m) :
    0 ≤ dilate m ψ r v :=
  mul_nonneg (Real.rpow_nonneg hr.le _) (hψ.2.2.1 _)

private lemma support_radius {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) :
    ∃ L : ℝ, 0 < L ∧ ∀ v : E m, ψ v ≠ 0 → ‖v‖ ≤ L := by
  obtain ⟨R, hR⟩ := hψ.2.1.isCompact.isBounded.subset_closedBall (0 : E m)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro v hv
  have hm : v ∈ tsupport ψ := subset_tsupport ψ hv
  have h := Metric.mem_closedBall.mp (hR hm)
  rw [dist_zero_right] at h
  exact h.trans (le_max_left _ _)

private lemma dilation_support {ψ : E m → ℝ}
    {L r : ℝ} (hr : 0 < r)
    (hL : ∀ v : E m, ψ v ≠ 0 → ‖v‖ ≤ L)
    (v : E m) (hv : dilate m ψ r v ≠ 0) :
    ‖v‖ ≤ L * r := by
  have hn : ψ (r⁻¹ • v) ≠ 0 := by
    intro h
    exact hv (by simp [dilate, h])
  have h := hL _ hn
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hr).mp h

private lemma convolution_dom {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hs : ∀ v : E m, ψ v ≠ 0 → ‖v‖ ≤ L)
    {f : Mat k m × E m → ℝ} (hf : Continuous f) (p : Mat k m × E m) :
    Integrable (fun v : E m ↦ dilate m ψ r v * f (p.1, p.2 - v)) ∧
      |∫ v : E m, dilate m ψ r v * f (p.1, p.2 - v)| ≤ shift (L * r) f p := by
  let B := shift (L * r) f p
  have hR := mul_nonneg hL.le hr.le
  have hdi := dilation_integrable hψ hr
  have hd : Continuous (dilate m ψ r) := by
    unfold dilate
    have hc : Continuous (fun v : E m ↦ r⁻¹ • v) := by fun_prop
    exact continuous_const.mul (hψ.1.continuous.comp hc)
  have hdom : ∀ v : E m, |dilate m ψ r v * f (p.1, p.2 - v)| ≤
      dilate m ψ r v * B := by
    intro v
    by_cases hv : dilate m ψ r v = 0
    · simp [hv]
    rw [abs_mul, abs_of_nonneg (dilation_nn hψ hr v)]
    apply mul_le_mul_of_nonneg_left _ (dilation_nn hψ hr v)
    have ht := le_shift hR hf p (-v)
      (by simpa using dilation_support hr hs v hv)
    simpa [B, sub_eq_add_neg] using ht
  have hi : Integrable (fun v : E m ↦ dilate m ψ r v * f (p.1, p.2 - v)) := by
    refine (hdi.mul_const B).mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · exact (hd.mul (hf.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hdom v
  refine ⟨hi, ?_⟩
  calc
    |∫ v : E m, dilate m ψ r v * f (p.1, p.2 - v)| ≤
        ∫ v : E m, |dilate m ψ r v * f (p.1, p.2 - v)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ v : E m, dilate m ψ r v * B :=
      integral_mono hi.abs (hdi.mul_const B) hdom
    _ = _ := by rw [integral_mul_const, dilation_mass hψ hr, one_mul]

private lemma convolution_block (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {L : ℝ} (hL : 0 < L) (hs : ∀ v : E m, ψ v ≠ 0 → ‖v‖ ≤ L)
    (q n : ℕ) (p : Mat k m × E m) :
    |∑ j ∈ Finset.range (n + 1), mollBand ctx ψ q (scale n) j p| ≤
      shift (L * scale n) (block ctx q [] n) p := by
  let F : ℕ → E m → ℝ := fun j v ↦
    dilate m ψ (scale n) v * band ctx q j (p.1, p.2 - v)
  have hi : ∀ j ∈ Finset.range (n + 1), Integrable (F j) := by
    intro j _
    exact (convolution_dom hψ hL (scale_pos n) hs
      (band_smooth ctx q j).continuous p).1
  have he := (finite_integral (Finset.range (n + 1)) F hi).2
  change |∑ j ∈ Finset.range (n + 1), ∫ v, F j v| ≤ _
  rw [← he]
  have h := (convolution_dom hψ hL (scale_pos n) hs
    (block_continuous ctx q n []) p).2
  simpa [F, block, jet, iterPartialU, Finset.mul_sum] using h

private lemma uniform_gain (ctx : Sec2Data m k) (d : ℕ) (hd : (d : ℝ) < ctx.α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, ∀ b : OutputMultiIndex m, b.length ≤ d →
      ∫ p, |ctx.bandJ q b (fun _ ↦ 1) p| ∂(ctx.Λ q) ≤ (ctx.ℓ q) ^ c := by
  induction d with
  | zero =>
    obtain ⟨c, hc, he⟩ := cutoffGain_all ctx 0 hd
    refine ⟨c, hc, ?_⟩
    filter_upwards [he] with q hq
    intro b hb
    exact hq b (fun _ ↦ 1) (by omega) measurable_const (fun _ ↦ by simp)
  | succ d ih =>
    have hd' : (d : ℝ) < ctx.α := by
      push_cast at hd
      linarith
    obtain ⟨c, hc, he⟩ := ih hd'
    obtain ⟨c', hc', he'⟩ := cutoffGain_all ctx (d + 1) hd
    refine ⟨min c c', lt_min hc hc', ?_⟩
    filter_upwards [he, he'] with q hq hq'
    intro b hb
    obtain ⟨hl, hl1⟩ := ctx.hℓ_pos q
    by_cases h : b.length ≤ d
    · exact (hq b h).trans
        (Real.rpow_le_rpow_of_exponent_ge hl hl1 (min_le_left _ _))
    · exact (hq' b (fun _ ↦ 1) (by omega) measurable_const
        (fun _ ↦ by simp)).trans
        (Real.rpow_le_rpow_of_exponent_ge hl hl1 (min_le_right _ _))

private lemma choose_exponent (ctx : Sec2Data m k) {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) :
    ∃ a' : ℝ, 0 < a' ∧ a' < ctx.a ∧ a' * β ≤ c ∧
      a' * β ≤ ctx.a * (ctx.α0 / 2) := by
  have hα₀ : 0 < ctx.α0 := ctx.hα0
  let t := min c (ctx.a * (ctx.α0 / 2))
  have ht : 0 < t := lt_min hc (mul_pos ctx.ha (half_pos hα₀))
  obtain ⟨a', ha', ha⟩ := exists_between
    (lt_min ctx.ha (div_pos ht hβ))
  have h := (lt_div_iff₀ hβ).mp (lt_of_lt_of_le ha (min_le_right _ _))
  exact ⟨a', ha', lt_of_lt_of_le ha (min_le_left _ _),
    h.le.trans (min_le_left _ _), h.le.trans (min_le_right _ _)⟩

private lemma gain_at_scale (ctx : Sec2Data m k)
    {q n : ℕ} {a' β c : ℝ} (hβ : 0 < β) (hc : a' * β ≤ c)
    (hr : ctx.ℓ q ^ a' ≤ scale n) :
    ctx.ℓ q ^ c ≤ scale n ^ β := by
  obtain ⟨hl, hl1⟩ := ctx.hℓ_pos q
  calc
    ctx.ℓ q ^ c ≤ ctx.ℓ q ^ (a' * β) :=
      Real.rpow_le_rpow_of_exponent_ge hl hl1 hc
    _ = (ctx.ℓ q ^ a') ^ β := Real.rpow_mul hl.le _ _
    _ ≤ scale n ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hl.le _) hr hβ.le

private lemma retained_scale (ctx : Sec2Data m k)
    {q n : ℕ} {a' : ℝ} (ha' : a' < ctx.a)
    (hr : ctx.ℓ q ^ a' ≤ scale n) :
    n ≤ ctx.jMax q := by
  obtain ⟨hl, hl1⟩ := ctx.hℓ_pos q
  exact (ctx.jMax_spec q n).2
    ((Real.rpow_le_rpow_of_exponent_ge hl hl1 ha'.le).trans hr)

private lemma jet_estimate (ctx : Sec2Data m k) (i : ℕ)
    {L : ℝ} (hL : 0 < L) :
    ∃ K : Fee ctx, ∀ q j, j ≤ ctx.jMax q →
      ∀ b : OutputMultiIndex m, b.length = i →
      ∀ R : ℝ, 0 ≤ R → R ≤ L * scale j →
        Est (ctx.Λ q) (shift R (jet ctx q b j))
          (K.val q * scale j ^ (ctx.α - (i : ℝ))) := by
  obtain ⟨C, hC, hsup⟩ := ctx.hBand.band_sup_sq
    ctx.B_chart ctx.R_s ctx.R_o L ctx.hB_chart ctx.hR_s ctx.hR_o hL
    i ctx.θ ctx.D ctx.B_out ctx.hθ0 ctx.hθk
  let S := squareFee (boundMu ctx) (boundNu ctx) C hC
  refine ⟨plus (totalMass ctx) S, ?_⟩
  intro q j hj b hb R hR hR'
  letI := output_finite ctx q
  have ht := scale_pos j
  have ht1 := scale_le_one j
  obtain ⟨hμ, _, hCμ, hξ, hCξ, hν, _, hCν⟩ := ctx.h_nn q
  obtain ⟨hsμ, hmμ, hsξ, hmξ, hbξ, hsν⟩ := ctx.h_supp q
  obtain ⟨hbμ, hbν⟩ := ctx.h_fin q j ((ctx.jMax_spec q j).1 hj)
  have hsq := hsup j (ctx.μ q) (ctx.ξ q) (ctx.ν q)
    (ctx.M_μ q) (ctx.C_μ q) (ctx.M_ξ q) (ctx.C_ξ q)
    (ctx.M_ν q) (ctx.C_ν q) (fun _ ↦ 1)
    hμ hCμ hξ hCξ hν hCν hsμ hmμ hbμ hsξ hmξ
    (hbξ (scale j) ht ht1)
    (by
      filter_upwards [hsν, hbν] with A hA hA'
      exact ⟨hA.1, hA.2, hA'⟩)
    measurable_const (fun _ ↦ by simp)
  have hf := (jet_diff ctx q j b).continuous
  have ht' : 0 < scale j ^ (ctx.α - (i : ℝ)) := Real.rpow_pos_of_pos ht _
  change Est (ctx.Λ q) _ (((totalMass ctx).val q + S.val q) * _)
  apply est_from_square (shift_measurable hR hf) (shift_nn hR hf)
    ht' (S.nn q) (output_mass_real ctx q)
  have he : (scale j ^ (ctx.α - (i : ℝ))) ^ 2 =
      scale j ^ (2 * (ctx.α - (i : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
    ring_nf
  rw [he]
  have hS : S.val q = C * (ctx.C_μ q + ctx.M_μ q) ^ 2 *
      (ctx.C_ν q + ctx.M_ν q) * (ctx.C_ξ q + ctx.M_ξ q) :=
    squareFee_val (boundMu ctx) (boundNu ctx) C hC q
  rw [hS]
  refine le_trans (lintegral_mono fun p ↦ ?_) hsq
  obtain ⟨v, hv, hv', _⟩ := shift_max hR hf p
  have hdist : dist (p.1, p.2 + v) p ≤ L * scale j := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left,
      max_eq_right (norm_nonneg _)]
    exact hv.trans hR'
  refine le_iSup_of_le (p.1, p.2 + v) (le_iSup_of_le hdist ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [hv']
  have hder := (jet_calculus (band_smooth ctx q j) b).2 (p.1, p.2 + v)
  rw [hb] at hder
  exact pow_le_pow_left₀ (abs_nonneg _) hder 2

private lemma jet_center_estimate (ctx : Sec2Data m k) (i : ℕ) :
    ∃ K : Fee ctx, ∀ q j, j ≤ ctx.jMax q →
      ∀ b : OutputMultiIndex m, b.length = i →
        Est (ctx.Λ q) (fun p ↦ |jet ctx q b j p|)
          (K.val q * scale j ^ (ctx.α - (i : ℝ))) := by
  obtain ⟨K, hK⟩ := jet_estimate ctx i zero_lt_one
  refine ⟨K, ?_⟩
  intro q j hj b hb
  have hf := (jet_diff ctx q j b).continuous
  exact est_mono (hK q j hj b hb 0 le_rfl (by simpa using (scale_pos j).le))
    hf.abs.measurable (fun _ ↦ abs_nonneg _) (center_le_shift le_rfl hf)

private lemma moll_estimates (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) :
    ∃ K₀ K : Fee ctx, ∀ q : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ j : ℕ, Est (ctx.Λ q) (fun p ↦ |mollBand ctx ψ q r j p|)
        (K₀.val q * scale j ^ ctx.α0)) ∧
      (∀ j : ℕ, j ≤ ctx.jMax q →
        Est (ctx.Λ q) (fun p ↦ |mollBand ctx ψ q r j p|)
          (K.val q * scale j ^ ctx.α)) ∧
      (∀ᵐ p ∂(ctx.Λ q), mollifyProj ψ r (ctx.μ q) p.1 p.2 =
        ∑' j : ℕ, mollBand ctx ψ q r j p) := by
  obtain ⟨C₀, hC₀, h₀⟩ := ctx.hBand.band_mollify
    ctx.B_chart ctx.R_s ctx.R_o ctx.hB_chart ctx.hR_s ctx.hR_o
    ψ hψ ctx.θ ctx.D_0 ctx.B_0 ctx.hθ0 ctx.hθk
  obtain ⟨C, hC, h⟩ := ctx.hBand.band_mollify
    ctx.B_chart ctx.R_s ctx.R_o ctx.hB_chart ctx.hR_s ctx.hR_o
    ψ hψ ctx.θ ctx.D ctx.B_out ctx.hθ0 ctx.hθk
  let S₀ := squareFee (boundMuZero ctx) (boundNuZero ctx) C₀ hC₀
  let S := squareFee (boundMu ctx) (boundNu ctx) C hC
  refine ⟨plus (totalMass ctx) S₀, plus (totalMass ctx) S, ?_⟩
  intro q r hr hr1
  letI := output_finite ctx q
  obtain ⟨hμ, hCμ₀, hCμ, hξ, hCξ, hν, hCν₀, hCν⟩ := ctx.h_nn q
  obtain ⟨hsμ, hmμ, hsξ, hmξ, hbξ, hsν⟩ := ctx.h_supp q
  obtain ⟨hbμ₀, hbν₀⟩ := ctx.h_all q
  obtain ⟨hband₀, hsum⟩ := h₀ r hr hr1 (ctx.μ q) (ctx.ξ q) (ctx.ν q)
    (ctx.M_μ q) (ctx.C_μ0 q) (ctx.M_ξ q) (ctx.C_ξ q)
    (ctx.M_ν q) (ctx.C_ν0 q) hμ hCμ₀ hξ hCξ hν hCν₀
    hsμ hmμ hsξ hmξ hsν
  have hband := (h r hr hr1 (ctx.μ q) (ctx.ξ q) (ctx.ν q)
    (ctx.M_μ q) (ctx.C_μ q) (ctx.M_ξ q) (ctx.C_ξ q)
    (ctx.M_ν q) (ctx.C_ν q) hμ hCμ hξ hCξ hν hCν
    hsμ hmμ hsξ hmξ hsν).1
  refine ⟨?_, ?_, hsum ctx.hα0 hbμ₀ hbξ hbν₀⟩
  · intro j
    have ht := scale_pos j
    have ht1 := scale_le_one j
    have hsq := hband₀ j (hbμ₀ _ ht ht1) (hbξ _ ht ht1)
      (by
        filter_upwards [hbν₀] with A hA
        exact hA _ ht ht1)
    change Est (ctx.Λ q) _ (((totalMass ctx).val q + S₀.val q) * _)
    apply est_from_square (mollBand_measurable ctx hψ q r j).abs
      (fun _ ↦ abs_nonneg _) (Real.rpow_pos_of_pos ht _) (S₀.nn q)
      (output_mass_real ctx q)
    have he : (scale j ^ ctx.α0) ^ 2 = scale j ^ (2 * ctx.α0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
      ring_nf
    have hS : S₀.val q = C₀ * (ctx.C_μ0 q + ctx.M_μ q) ^ 2 *
        (ctx.C_ν0 q + ctx.M_ν q) * (ctx.C_ξ q + ctx.M_ξ q) :=
      squareFee_val (boundMuZero ctx) (boundNuZero ctx) C₀ hC₀ q
    simp only [sq_abs, he, hS]
    exact hsq
  · intro j hj
    have ht := scale_pos j
    have ht1 := scale_le_one j
    obtain ⟨hbμ, hbν⟩ := ctx.h_fin q j ((ctx.jMax_spec q j).1 hj)
    have hsq := hband j hbμ (hbξ _ ht ht1) hbν
    change Est (ctx.Λ q) _ (((totalMass ctx).val q + S.val q) * _)
    apply est_from_square (mollBand_measurable ctx hψ q r j).abs
      (fun _ ↦ abs_nonneg _) (Real.rpow_pos_of_pos ht _) (S.nn q)
      (output_mass_real ctx q)
    have he : (scale j ^ ctx.α) ^ 2 = scale j ^ (2 * ctx.α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
      ring_nf
    have hS : S.val q = C * (ctx.C_μ q + ctx.M_μ q) ^ 2 *
        (ctx.C_ν q + ctx.M_ν q) * (ctx.C_ξ q + ctx.M_ξ q) :=
      squareFee_val (boundMu ctx) (boundNu ctx) C hC q
    simp only [sq_abs, he, hS]
    exact hsq

private lemma coarse_top (ctx : Sec2Data m k)
    {L β : ℝ} (hL : 0 < L) (hβα : β < ctx.α)
    (i : ℕ) (hi : β ≤ (i : ℝ)) :
    ∃ K : Fee ctx, ∀ q n, n ≤ ctx.jMax q →
      ∀ b : OutputMultiIndex m, b.length = i →
        Est (ctx.Λ q) (shift (L * scale n) (block ctx q b n))
          (K.val q * scale n ^ (β - (i : ℝ))) := by
  obtain ⟨A, hA⟩ := jet_estimate ctx i hL
  refine ⟨times A (geometricFee ctx (ctx.α - β)), ?_⟩
  intro q n hn b hb
  let R := L * scale n
  have hR : 0 ≤ R := mul_nonneg hL.le (scale_pos n).le
  have hf := block_continuous ctx q n b
  have he := est_sum (μ := ctx.Λ q) (Finset.range (n + 1))
    (fun j ↦ shift R (jet ctx q b j))
    (fun j ↦ A.val q * scale j ^ (ctx.α - (i : ℝ))) (by
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact hA q j (hj'.trans hn) b hb R hR
        (mul_le_mul_of_nonneg_left (scale_anti hj') hL.le))
  have hd : ∀ p, shift R (block ctx q b n) p ≤
      ∑ j ∈ Finset.range (n + 1), shift R (jet ctx q b j) p := by
    intro p
    obtain ⟨v, hv, hv', _⟩ := shift_max hR hf p
    rw [hv']
    unfold block
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦
        le_shift hR (jet_diff ctx q j b).continuous p v hv)
  apply est_weaken (est_mono he (shift_measurable hR hf) (shift_nn hR hf) hd)
  let r := scale n ^ (β - (i : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg (scale_pos n).le _
  calc
    ∑ j ∈ Finset.range (n + 1), A.val q * scale j ^ (ctx.α - (i : ℝ))
        ≤ ∑ j ∈ Finset.range (n + 1), A.val q * (r * scale j ^ (ctx.α - β)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left
            (split_coarse (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi) (A.nn q)
    _ = A.val q * (r * ∑ j ∈ Finset.range (n + 1), scale j ^ (ctx.α - β)) := by
          simp only [Finset.mul_sum]
    _ ≤ A.val q * (r * geom (ctx.α - β)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_scale_le (sub_pos.mpr hβα) _) hr) (A.nn q)
    _ = _ := by
          change A.val q * (r * geom (ctx.α - β)) = A.val q * geom (ctx.α - β) * r
          ring

private lemma block_center (ctx : Sec2Data m k)
    {β : ℝ} (hβα : β < ctx.α) (i : ℕ) (hi : (i : ℝ) ≤ β) :
    ∃ K : Fee ctx, ∀ q n, n ≤ ctx.jMax q →
      ∀ b : OutputMultiIndex m, b.length = i →
      (∫ p, |ctx.bandJ q b (fun _ ↦ 1) p| ∂(ctx.Λ q) ≤ scale n ^ β) →
      Est (ctx.Λ q) (fun p ↦ |block ctx q b n p|)
        (K.val q * scale n ^ (β - (i : ℝ))) := by
  obtain ⟨A, hA⟩ := jet_center_estimate ctx i
  refine ⟨plus (fixed ctx 1 zero_le_one)
    (times A (geometricFee ctx (ctx.α - β))), ?_⟩
  intro q n hn b hb hgain
  let s := Finset.range (ctx.jMax q + 1)
  let u := Finset.range (n + 1)
  have hus : u ⊆ s := Finset.range_mono (Nat.succ_le_succ hn)
  have hint : ∀ j ∈ s, Integrable (jet ctx q b j) (ctx.Λ q) := by
    intro j hj
    have hj' : j ≤ ctx.jMax q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact est_abs_integrable (jet_diff ctx q j b).continuous.measurable
      (hA q j hj' b hb)
  have hf : Est (ctx.Λ q) (fun p ↦ |ctx.bandJ q b (fun _ ↦ 1) p|)
      (scale n ^ β) := by
    exact ⟨(finite_integral s (jet ctx q b) hint).1.abs, hgain⟩
  have ht := est_sum (μ := ctx.Λ q) (s \ u)
    (fun j p ↦ |jet ctx q b j p|)
    (fun j ↦ A.val q * scale j ^ (ctx.α - (i : ℝ))) (by
      intro j hj
      have hj' : j ≤ ctx.jMax q :=
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      exact hA q j hj' b hb)
  have hd : ∀ p, |block ctx q b n p| ≤ |ctx.bandJ q b (fun _ ↦ 1) p| +
      ∑ j ∈ s \ u, |jet ctx q b j p| := by
    intro p
    have he : ctx.bandJ q b (fun _ ↦ 1) p =
        (∑ j ∈ s \ u, jet ctx q b j p) + block ctx q b n p := by
      exact (Finset.sum_sdiff hus).symm
    have he' : block ctx q b n p = ctx.bandJ q b (fun _ ↦ 1) p -
        ∑ j ∈ s \ u, jet ctx q b j p := by linarith
    rw [he']
    exact (abs_sub _ _).trans
      (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  apply est_weaken (est_mono (est_add hf ht)
    (block_continuous ctx q n b).abs.measurable (fun _ ↦ abs_nonneg _) hd)
  let r := scale n ^ (β - (i : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg (scale_pos n).le _
  have hr' : scale n ^ β ≤ r :=
    Real.rpow_le_rpow_of_exponent_ge (scale_pos n) (scale_le_one n)
      (sub_le_self _ (by positivity))
  have htail : (∑ j ∈ s \ u, A.val q * scale j ^ (ctx.α - (i : ℝ))) ≤
      A.val q * (r * geom (ctx.α - β)) := by
    calc
      _ ≤ ∑ j ∈ s \ u, A.val q * (r * scale j ^ (ctx.α - β)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : n ≤ j := by
          have h := (Finset.mem_sdiff.mp hj).2
          simp only [u, Finset.mem_range, not_lt] at h
          omega
        exact mul_le_mul_of_nonneg_left (split_medium hj' hi) (A.nn q)
      _ = A.val q * (r * ∑ j ∈ s \ u, scale j ^ (ctx.α - β)) := by
        simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_scale_le (sub_pos.mpr hβα) _) hr) (A.nn q)
  refine (add_le_add hr' htail).trans_eq ?_
  change r + A.val q * (r * geom (ctx.α - β)) =
    (1 + A.val q * geom (ctx.α - β)) * r
  ring

private lemma coarse_induction (ctx : Sec2Data m k)
    {L β : ℝ} (hL : 0 < L) (hβα : β < ctx.α)
    (d : ℕ) (hd : (d : ℝ) ≤ β) (hd' : β < (d : ℝ) + 1) :
    ∀ t i : ℕ, i + t = d + 1 →
      ∃ K : Fee ctx, ∀ q n, n ≤ ctx.jMax q →
        (∀ b : OutputMultiIndex m, b.length ≤ d →
          ∫ p, |ctx.bandJ q b (fun _ ↦ 1) p| ∂(ctx.Λ q) ≤ scale n ^ β) →
        ∀ b : OutputMultiIndex m, b.length = i →
          Est (ctx.Λ q) (shift (L * scale n) (block ctx q b n))
            (K.val q * scale n ^ (β - (i : ℝ))) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    have hie : i = d + 1 := by omega
    have hβi : β ≤ (i : ℝ) := by
      rw [hie, Nat.cast_add, Nat.cast_one]
      exact hd'.le
    obtain ⟨K, hK⟩ := coarse_top ctx hL hβα i hβi
    exact ⟨K, fun q n hn _ b hb ↦ hK q n hn b hb⟩
  | succ t ih =>
    intro i hi
    have hid : i ≤ d := by omega
    have hiβ : (i : ℝ) ≤ β := (Nat.cast_le.mpr hid).trans hd
    obtain ⟨A, hA⟩ := block_center ctx hβα i hiβ
    obtain ⟨B, hB⟩ := ih (i + 1) (by omega)
    let M := fixed ctx (m : ℝ) (by positivity)
    let P := fixed ctx L hL.le
    refine ⟨plus A (times P (times M B)), ?_⟩
    intro q n hn hg b hb
    have hc := hA q n hn b hb (hg b (hb.le.trans hid))
    have hs := est_sum (μ := ctx.Λ q) (Finset.univ : Finset (Fin m))
      (fun a ↦ shift (L * scale n) (block ctx q (a :: b) n))
      (fun _ ↦ B.val q * scale n ^ (β - ((i + 1 : ℕ) : ℝ))) (by
        intro a _
        exact hB q n hn hg (a :: b) (by simp [hb]))
    have hR := mul_nonneg hL.le (scale_pos n).le
    have hsum := est_add hc (est_mul hR hs)
    have hf := block_continuous ctx q n b
    apply est_weaken (est_mono hsum (shift_measurable hR hf)
      (shift_nn hR hf) (block_shift_mvt ctx q n b hR))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hp : scale n * scale n ^ (β - ((i : ℝ) + 1)) =
        scale n ^ (β - (i : ℝ)) := by
      calc
        _ = scale n ^ (1 : ℝ) * scale n ^ (β - ((i : ℝ) + 1)) := by
          rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add (scale_pos n)]
          congr 1
          ring
    change A.val q * scale n ^ (β - (i : ℝ)) +
        L * scale n * ((m : ℝ) * (B.val q * scale n ^ (β - ((i : ℝ) + 1)))) ≤
      (A.val q + L * ((m : ℝ) * B.val q)) * scale n ^ (β - (i : ℝ))
    apply le_of_eq
    calc
      _ = A.val q * scale n ^ (β - (i : ℝ)) +
          L * ((m : ℝ) * B.val q) *
            (scale n * scale n ^ (β - ((i : ℝ) + 1))) := by ring
      _ = _ := by rw [hp]; ring

private lemma coarse_estimate (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {β : ℝ} (hβα : β < ctx.α) (d : ℕ)
    (hd : (d : ℝ) ≤ β) (hd' : β < (d : ℝ) + 1) :
    ∃ K : Fee ctx, ∀ q n, n ≤ ctx.jMax q →
      (∀ b : OutputMultiIndex m, b.length ≤ d →
        ∫ p, |ctx.bandJ q b (fun _ ↦ 1) p| ∂(ctx.Λ q) ≤ scale n ^ β) →
      Est (ctx.Λ q)
        (fun p ↦ |∑ j ∈ Finset.range (n + 1), mollBand ctx ψ q (scale n) j p|)
        (K.val q * scale n ^ β) := by
  obtain ⟨L, hL, hs⟩ := support_radius hψ
  obtain ⟨K, hK⟩ := coarse_induction ctx hL hβα d hd hd' (d + 1) 0 (by omega)
  refine ⟨K, ?_⟩
  intro q n hn hg
  have he := hK q n hn hg [] rfl
  simp only [Nat.cast_zero, sub_zero] at he
  refine est_mono he ?_ (fun _ ↦ abs_nonneg _)
    (convolution_block ctx hψ hL hs q n)
  exact (Finset.measurable_fun_sum _ fun j _ ↦
    mollBand_measurable ctx hψ q (scale n) j).abs

private lemma sum_integral_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (F : ℕ → X → ℝ) (f : X → ℝ)
    (hF : ∀ j, Integrable (F j) μ)
    (hFs : Summable fun j ↦ ∫ x, |F j x| ∂μ)
    (he : ∀ᵐ x ∂μ, f x = ∑' j, F j x)
    (n : ℕ) {A : ℝ}
    (hc : Est μ (fun x ↦ |∑ j ∈ Finset.range (n + 1), F j x|) A)
    (g : ℕ → ℝ) (hg : Summable g) (hgn : ∀ j, 0 ≤ g j)
    (ht : ∀ j, n < j → ∫ x, |F j x| ∂μ ≤ g j) :
    (∫ x, f x ∂μ) ≤ A + ∑' j, g j := by
  have hFs' : Summable fun j ↦ ∫ x, ‖F j x‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using hFs
  have hsum : HasSum (fun j ↦ ∫ x, F j x ∂μ) (∫ x, f x ∂μ) := by
    rw [integral_congr_ae he]
    exact hasSum_integral_of_summable_integral_norm hF hFs'
  apply le_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (n + 1)] with N hN
  let s := Finset.range N
  let u := Finset.range (n + 1)
  have hu : u ⊆ s := Finset.range_mono hN
  have hhead : (∑ j ∈ u, ∫ x, F j x ∂μ) ≤ A := by
    have hf := finite_integral u F (fun j _ ↦ hF j)
    rw [← hf.2]
    exact (le_abs_self _).trans
      (abs_integral_le_integral_abs.trans hc.2)
  have htail : (∑ j ∈ s \ u, ∫ x, F j x ∂μ) ≤ ∑' j, g j := by
    refine le_trans (Finset.sum_le_sum ?_) (hg.sum_le_tsum (s \ u) (fun j _ ↦ hgn j))
    intro j hj
    have hj' := (Finset.mem_sdiff.mp hj).2
    simp only [u, Finset.mem_range, not_lt] at hj'
    exact (le_abs_self _).trans
      (abs_integral_le_integral_abs.trans (ht j (by omega)))
  change (∑ j ∈ s, ∫ x, F j x ∂μ) ≤ _
  rw [← Finset.sum_sdiff hu, add_comm]
  exact add_le_add hhead htail

private lemma finish_scales (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {β : ℝ} (hβ : 0 < β) (hβα : β < ctx.α)
    {a' : ℝ} (ha' : a' < ctx.a)
    (haβ : a' * β ≤ ctx.a * (ctx.α0 / 2))
    (d : ℕ) (hd : (d : ℝ) ≤ β) (hd' : β < (d : ℝ) + 1) :
    ∃ K : Fee ctx, ∀ q n, ctx.ℓ q ^ a' ≤ scale n →
      (∀ b : OutputMultiIndex m, b.length ≤ d →
        ∫ p, |ctx.bandJ q b (fun _ ↦ 1) p| ∂(ctx.Λ q) ≤ scale n ^ β) →
      (∫ p, mollifyProj ψ (scale n) (ctx.μ q) p.1 p.2 ∂(ctx.Λ q)) ≤
        K.val q * scale n ^ β := by
  obtain ⟨A, hA⟩ := coarse_estimate ctx hψ hβα d hd hd'
  obtain ⟨B₀, B, hB⟩ := moll_estimates ctx hψ
  let e := ctx.α - β
  let e₀ := ctx.α0 / 2
  have he : 0 < e := sub_pos.mpr hβα
  have hα₀ : 0 < ctx.α0 := ctx.hα0
  have he₀ : 0 < e₀ := half_pos hα₀
  let T := plus (times B (geometricFee ctx e)) (times B₀ (geometricFee ctx e₀))
  refine ⟨plus A T, ?_⟩
  intro q n hr hg
  have hn := retained_scale ctx ha' hr
  have hc := hA q n hn hg
  obtain ⟨h₀, h, hsum⟩ := hB q (scale n) (scale_pos n) (scale_le_one n)
  let F := mollBand ctx ψ q (scale n)
  let r := scale n ^ β
  have hrn : 0 ≤ r := Real.rpow_nonneg (scale_pos n).le _
  have hF : ∀ j, Integrable (F j) (ctx.Λ q) := fun j ↦
    est_abs_integrable (mollBand_measurable ctx hψ q (scale n) j) (h₀ j)
  have hFs : Summable fun j ↦ ∫ p, |F j p| ∂(ctx.Λ q) := by
    apply Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun j ↦ (h₀ j).2)
    exact (summable_scale hα₀).mul_left (B₀.val q)
  let g := fun j : ℕ ↦ (B.val q * r) * scale j ^ e +
    (B₀.val q * r) * scale j ^ e₀
  have hgs : Summable g :=
    ((summable_scale he).mul_left (B.val q * r)).add
      ((summable_scale he₀).mul_left (B₀.val q * r))
  have hgn : ∀ j, 0 ≤ g j := by
    intro j
    exact add_nonneg
      (mul_nonneg (mul_nonneg (B.nn q) hrn) (Real.rpow_nonneg (scale_pos j).le _))
      (mul_nonneg (mul_nonneg (B₀.nn q) hrn) (Real.rpow_nonneg (scale_pos j).le _))
  have ht : ∀ j, n < j → ∫ p, |F j p| ∂(ctx.Λ q) ≤ g j := by
    intro j hj
    by_cases hj' : j ≤ ctx.jMax q
    · have hpow : scale j ^ ctx.α ≤ r * scale j ^ e := by
        simpa [r, e] using
          (split_medium (α := ctx.α) (β := β) (x := 0) hj.le hβ.le)
      calc
        _ ≤ B.val q * scale j ^ ctx.α := (h j hj').2
        _ ≤ B.val q * (r * scale j ^ e) :=
          mul_le_mul_of_nonneg_left hpow (B.nn q)
        _ = (B.val q * r) * scale j ^ e := (mul_assoc _ _ _).symm
        _ ≤ g j := le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (B₀.nn q) hrn) (Real.rpow_nonneg (scale_pos j).le _))
    · have hj'' : scale j < ctx.ℓ q ^ ctx.a :=
        lt_of_not_ge (fun hle ↦ hj' ((ctx.jMax_spec q j).2 hle))
      have hpow : scale j ^ ctx.α0 ≤ r * scale j ^ e₀ :=
        split_fine (ctx.hℓ_pos q).1 (ctx.hℓ_pos q).2 hα₀ hβ haβ hr hj''
      calc
        _ ≤ B₀.val q * scale j ^ ctx.α0 := (h₀ j).2
        _ ≤ B₀.val q * (r * scale j ^ e₀) :=
          mul_le_mul_of_nonneg_left hpow (B₀.nn q)
        _ = (B₀.val q * r) * scale j ^ e₀ := (mul_assoc _ _ _).symm
        _ ≤ g j := le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg (B.nn q) hrn) (Real.rpow_nonneg (scale_pos j).le _))
  have hsumeq : (∑' j, g j) = T.val q * r := by
    unfold g
    rw [Summable.tsum_add ((summable_scale he).mul_left (B.val q * r))
      ((summable_scale he₀).mul_left (B₀.val q * r)),
      tsum_mul_left, tsum_mul_left]
    change B.val q * r * geom e + B₀.val q * r * geom e₀ =
      (B.val q * geom e + B₀.val q * geom e₀) * r
    ring
  have hfinal := sum_integral_tail F
    (fun p ↦ mollifyProj ψ (scale n) (ctx.μ q) p.1 p.2)
    hF hFs hsum n hc g hgs hgn ht
  rw [hsumeq] at hfinal
  refine hfinal.trans_eq ?_
  change A.val q * r + T.val q * r = (A.val q + T.val q) * r
  ring

end MollifyAux

open MollifyAux

/-- Core proof of Lemma 2.1 from `Sec2Data` and `cutoffGain_all`. -/
theorem lemma_2_1_of_data {m k : ℕ} (ctx : Sec2Data m k)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < ctx.α) :
    ∃ a' : ℝ, 0 < a' ∧ a' < ctx.a ∧
      ∃ C_out : ℕ → ℝ, IsSubpower ctx.ℓ C_out ∧
        ∀ᶠ q in atTop, ∀ (j : ℕ), (ctx.ℓ q) ^ a' ≤ (2 : ℝ) ^ (-(j : ℤ)) →
          ∫ p, mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (ctx.μ q) p.1 p.2 ∂(ctx.Λ q)
            ≤ C_out q * ((2 : ℝ) ^ (-(j : ℤ))) ^ β := by
  let d := ⌊β⌋₊
  have hd : (d : ℝ) ≤ β := Nat.floor_le hβ0.le
  have hd' : β < (d : ℝ) + 1 := Nat.lt_floor_add_one β
  obtain ⟨c, hc, hgain⟩ := uniform_gain ctx d (hd.trans_lt hβα)
  obtain ⟨a', ha'0, ha', hac, haβ⟩ := choose_exponent ctx hc hβ0
  obtain ⟨K, hK⟩ := finish_scales ctx hψ hβ0 hβα ha' haβ d hd hd'
  refine ⟨a', ha'0, ha', K.val, K.sub, ?_⟩
  filter_upwards [hgain] with q hq
  intro j hj
  exact hK q j hj (fun b hb ↦
    (hq b hb).trans (gain_at_scale ctx hβ0 hac hj))

end SparseCovers
