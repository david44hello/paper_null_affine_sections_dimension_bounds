-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.HeatTrace

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Source-weighted Fourier traces

Output and matrix derivatives.
-/

variable {k m : ℕ} {t : ℝ} {w v : Z k m → ℝ}

/-- The output derivative indexed by `L` of the projected heat density with
real source weight `w`. The source measure stays fixed as the matrix varies. -/
def Chart.weightedTrace (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (t : ℝ) (A : Mat k m) (u : E m) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ ξ : E m,
    ((L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
      Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
      (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg)).re *
    Real.exp (-(t * ‖ξ‖ ^ 2) / 2)

@[simp] theorem Chart.weightedTrace_one (Q : Chart k m) (L : List (Fin m)) (t : ℝ)
    (A : Mat k m) (u : E m) :
    Q.weightedTrace (fun _ ↦ 1) L t A u = Q.heatTrace L t A u := by
  have hA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have h (ξ : E m) : charFun (Q.avg.map (PA A)) (-ξ) =
      ∫ y, Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg := by
    rw [charFun_apply, integral_map hA.aemeasurable (by fun_prop)]
  simp only [weightedTrace, heatTrace, Complex.ofReal_one, one_mul, h]

theorem Chart.weightedTrace_congr (Q : Chart k m) (h : w =ᵐ[Q.avg] v)
    (L : List (Fin m)) (t : ℝ) (A : Mat k m) (u : E m) :
    Q.weightedTrace w L t A u = Q.weightedTrace v L t A u := by
  have he (ξ : E m) :
      (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg) =
      ∫ y, (v y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  simp only [weightedTrace, he]

/-! ### Bounds at the source and in frequency -/

private local instance matrixFirstCountable : FirstCountableTopology (Mat k m) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin k → ℝ))

namespace WeightedTrace

variable {Q : Chart k m}

private def source (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) (y : Z k m) : ℂ :=
  (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I)

private def transform (Q : Chart k m) (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) : ℂ :=
  ∫ y, source w A ξ y ∂Q.avg

private theorem source_norm (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) (y : Z k m) :
    ‖source w A ξ y‖ = ‖w y‖ := by
  rw [source, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private theorem source_integrable (hw : Integrable w Q.avg) (A : Mat k m) (ξ : E m) :
    Integrable (source w A ξ) Q.avg := by
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun y ↦ Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I)) :=
    by fun_prop
  exact hw.norm.mono' ((hw.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
    he.aestronglyMeasurable) (ae_of_all _ fun y ↦ (source_norm w A ξ y).le)

private theorem transform_continuous (hw : Integrable w Q.avg) :
    Continuous (fun p : Mat k m × E m ↦ transform Q w p.1 p.2) := by
  refine continuous_of_dominated (F := fun p : Mat k m × E m ↦ source w p.1 p.2)
    (fun p ↦ (source_integrable hw p.1 p.2).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun y ↦ (source_norm w p.1 p.2 y).le) hw.norm
    (ae_of_all _ fun y ↦ ?_)
  have hA : Continuous (fun p : Mat k m × E m ↦ PA p.1 y) :=
    continuous_PA.comp (continuous_fst.prodMk continuous_const)
  unfold source
  fun_prop

private def symbol (L : List (Fin m)) (ξ : E m) : ℂ :=
  (L.map fun i ↦ Complex.I * (ξ i : ℂ)).prod

private theorem symbol_continuous (L : List (Fin m)) : Continuous (symbol L) := by
  induction L with
  | nil => exact continuous_const (y := (1 : ℂ))
  | cons i L ih =>
    have hc : Continuous (fun ξ : E m ↦ ξ i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul ih

private theorem symbol_bound (L : List (Fin m)) (ξ : E m) : ‖symbol L ξ‖ ≤ ‖ξ‖ ^ L.length := by
  induction L with
  | nil => simp [symbol]
  | cons i L ih =>
    change ‖Complex.I * (ξ i : ℂ) * symbol L ξ‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, List.length_cons,
      pow_succ']
    exact mul_le_mul (PiLp.norm_apply_le ξ i) ih (norm_nonneg _) (norm_nonneg _)

private def frequency (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (t : ℝ)
    (p : Tests k m) (ξ : E m) : ℂ :=
  symbol L ξ * Complex.exp ((inner ℝ p.2 ξ : ℂ) * Complex.I) * transform Q w p.1 ξ *
    (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)

private def major (Q : Chart k m) (w : Z k m → ℝ) (n : ℕ) (t : ℝ) (ξ : E m) : ℝ :=
  (‖ξ‖ ^ n * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) * ∫ y, ‖w y‖ ∂Q.avg

private theorem frequency_continuous (hw : Integrable w Q.avg) (L : List (Fin m)) (t : ℝ) :
    Continuous (fun x : Tests k m × E m ↦ frequency Q w L t x.1 x.2) := by
  have he : Continuous (fun x : Tests k m × E m ↦
      Complex.exp ((inner ℝ x.1.2 x.2 : ℂ) * Complex.I)) := by fun_prop
  have hg : Continuous (fun x : Tests k m × E m ↦
      (Real.exp (-(t * ‖x.2‖ ^ 2) / 2) : ℂ)) := by fun_prop
  exact ((((symbol_continuous L).comp continuous_snd).mul he).mul
    ((transform_continuous hw).comp (continuous_fst.fst.prodMk continuous_snd))).mul hg

private theorem frequency_bound (hw : Integrable w Q.avg) (L : List (Fin m))
    (t : ℝ) (p : Tests k m) (ξ : E m) :
    ‖frequency Q w L t p ξ‖ ≤ major Q w L.length t ξ := by
  have hb : ‖transform Q w p.1 ξ‖ ≤ ∫ y, ‖w y‖ ∂Q.avg :=
    norm_integral_le_of_norm_le hw.norm (ae_of_all _ fun y ↦ (source_norm w p.1 ξ y).le)
  rw [frequency, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, major, mul_right_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (symbol_bound L ξ) hb (norm_nonneg _) (by positivity)) (Real.exp_pos _).le

private theorem major_integrable (Q : Chart k m) (w : Z k m → ℝ) (n : ℕ) (ht : 0 < t) :
    Integrable (major Q w n t) := by
  refine Integrable.mul_const (f := fun ξ : E m ↦
    ‖ξ‖ ^ n * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) ?_ _
  rcases subsingleton_or_nontrivial (E m) with h | h
  · exact Integrable.of_finite
  · apply (integrable_fun_norm_addHaar (volume : Measure (E m))
      (f := fun r : ℝ ↦ r ^ n * Real.exp (-(t * r ^ 2) / 2))).2
    have hs : (-1 : ℝ) < ↑(Module.finrank ℝ (E m) - 1 + n) :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
    simpa only [Real.rpow_natCast, pow_add, smul_eq_mul, mul_assoc, ← neg_div,
      div_mul_eq_mul_div, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ht) hs

private theorem frequency_integrable (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (p : Tests k m) :
    Integrable (frequency Q w L t p) :=
  (major_integrable Q w L.length ht).mono'
    ((frequency_continuous hw L t).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ (frequency_bound hw L t p))

private theorem trace_eq (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (t : ℝ) (A : Mat k m) (u : E m) :
    Q.weightedTrace w L t A u =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ ξ, (frequency Q w L t (A,u) ξ).re := by
  simp only [frequency, Complex.re_mul_ofReal]
  rfl

private theorem trace_eq_re (hw : Integrable w Q.avg) (L : List (Fin m)) (ht : 0 < t)
    (A : Mat k m) (u : E m) :
    Q.weightedTrace w L t A u =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * (∫ ξ, frequency Q w L t (A,u) ξ).re := by
  rw [trace_eq]
  exact congrArg (fun r : ℝ ↦ (2 * Real.pi) ^ (-(m : ℝ) / 2) * r)
    (integral_re (frequency_integrable hw L ht (A,u)))

open scoped ComplexConjugate in
private theorem frequency_neg (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (t : ℝ) (p : Tests k m) (ξ : E m) :
    frequency Q w L t p (-ξ) = conj (frequency Q w L t p ξ) := by
  have hs : symbol L (-ξ) = conj (symbol L ξ) := by
    induction L with
    | nil => simp [symbol]
    | cons i L ih =>
      change Complex.I * ((-ξ) i : ℂ) * symbol L (-ξ) =
        conj (Complex.I * (ξ i : ℂ) * symbol L ξ)
      simp [ih]
  rw [frequency, frequency, norm_neg, map_mul, Complex.conj_ofReal]
  congr 1
  simp [hs, transform, source, ← integral_conj, ← Complex.exp_conj]

end WeightedTrace

open WeightedTrace

theorem Chart.integrable_weightedTrace_fourier (Q : Chart k m)
    (hw : Integrable w Q.avg) (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Integrable (fun ξ : E m ↦
      (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
        Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
        (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg) *
        (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)) :=
  frequency_integrable hw L ht (A,u)

open scoped ComplexConjugate in
/-- The full complex Fourier integral is real by conjugate symmetry. -/
theorem Chart.weightedTrace_eq_fourier (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    (Q.weightedTrace w L t A u : ℂ) =
      ((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * ∫ ξ : E m,
        (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
          Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
          (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg) *
          (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ) := by
  have hc : conj (∫ ξ, frequency Q w L t (A,u) ξ) = ∫ ξ, frequency Q w L t (A,u) ξ := by
    rw [← integral_conj]
    simp_rw [← frequency_neg]
    exact integral_neg_eq_self _ _
  rw [trace_eq_re hw L ht, Complex.ofReal_mul, Complex.conj_eq_iff_re.mp hc]
  rfl

theorem Chart.integrable_weightedTrace_integrand (Q : Chart k m)
    (hw : Integrable w Q.avg) (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Integrable (fun ξ : E m ↦
      ((L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
        Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
        (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg)).re *
      Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) := by
  have hi : Integrable (fun ξ ↦ (frequency Q w L t (A,u) ξ).re) :=
    (frequency_integrable hw L ht (A,u)).re
  simp only [frequency, Complex.re_mul_ofReal] at hi
  exact hi

theorem Chart.measurable_weightedTrace (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (t : ℝ) :
    Measurable (fun p : Tests k m ↦ Q.weightedTrace w L t p.1 p.2) := by
  simp_rw [trace_eq]
  exact measurable_const.mul ((Complex.continuous_re.comp
    (frequency_continuous hw L t)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable

theorem Chart.continuous_weightedTrace (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) :
    Continuous (fun p : Tests k m ↦ Q.weightedTrace w L t p.1 p.2) := by
  simp_rw [trace_eq_re hw L ht]
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  exact continuous_of_dominated (F := frequency Q w L t)
    (fun p ↦ (frequency_integrable hw L ht p).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ (frequency_bound hw L t p)) (major_integrable Q w L.length ht)
    (ae_of_all _ fun _ ↦ (frequency_continuous hw L t).comp
      (continuous_id.prodMk continuous_const))

theorem Chart.integrable_weightedTrace (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) :
    Integrable (fun p : Tests k m ↦ Q.weightedTrace w L t p.1 p.2) Q.tests := by
  refine Integrable.of_bound (Q.measurable_weightedTrace hw L t).aestronglyMeasurable
    (‖(2 * Real.pi) ^ (-(m : ℝ) / 2)‖ * ∫ ξ, major Q w L.length t ξ)
    (ae_of_all _ fun p ↦ ?_)
  rw [trace_eq_re hw L ht, norm_mul, Real.norm_eq_abs (Complex.re _)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_of_norm_le (major_integrable Q w L.length ht)
      (ae_of_all _ (frequency_bound hw L t p)))) (norm_nonneg _)

/-- Order zero agrees with the signed Gaussian integral, including for a
weight specified only almost everywhere. -/
theorem Chart.weightedTrace_nil (Q : Chart k m) (hw : Integrable w Q.avg)
    (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.weightedTrace w [] t A u = Q.weightedHeatZero w t A u := by
  let v := hw.aemeasurable.mk w
  have he : w =ᵐ[Q.avg] v := hw.aemeasurable.ae_eq_mk
  have hv : Integrable v Q.avg := hw.congr he
  have hzero : Q.weightedHeatZero w t A u = Q.weightedHeatZero v t A u := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
  rw [Q.weightedTrace_congr he, hzero]
  apply Complex.ofReal_injective
  rw [Q.weightedTrace_eq_fourier hv [] ht,
    Q.weightedHeatZero_eq_fourier (w := v) ht hw.aemeasurable.measurable_mk hv]
  simp only [List.map_nil, List.prod_nil, one_mul]

/-! ### Real linearity in the source weight -/

@[simp] theorem Chart.weightedTrace_zero (Q : Chart k m) (L : List (Fin m)) (t : ℝ)
    (A : Mat k m) (u : E m) : Q.weightedTrace (fun _ ↦ 0) L t A u = 0 := by
  simp [weightedTrace]

theorem Chart.weightedTrace_const_mul (Q : Chart k m) (w : Z k m → ℝ) (c : ℝ)
    (L : List (Fin m)) (t : ℝ) (A : Mat k m) (u : E m) :
    Q.weightedTrace (fun y ↦ c * w y) L t A u = c * Q.weightedTrace w L t A u := by
  have he (ξ : E m) : frequency Q (fun y ↦ c * w y) L t (A,u) ξ =
      (c : ℂ) * frequency Q w L t (A,u) ξ := by
    have hs (y : Z k m) : source (fun y ↦ c * w y) A ξ y = (c : ℂ) * source w A ξ y := by
      rw [source, source, Complex.ofReal_mul, mul_assoc]
    simp only [frequency, transform, hs, integral_const_mul]
    ring
  simp_rw [trace_eq, he, Complex.re_ofReal_mul]
  rw [integral_const_mul, mul_left_comm]

theorem Chart.weightedTrace_add (Q : Chart k m) (hw : Integrable w Q.avg)
    (hv : Integrable v Q.avg) (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.weightedTrace (fun y ↦ w y + v y) L t A u =
      Q.weightedTrace w L t A u + Q.weightedTrace v L t A u := by
  have he (ξ : E m) : frequency Q (fun y ↦ w y + v y) L t (A,u) ξ =
      frequency Q w L t (A,u) ξ + frequency Q v L t (A,u) ξ := by
    have hs (y : Z k m) : source (fun y ↦ w y + v y) A ξ y =
        source w A ξ y + source v A ξ y := by
      simp only [source, Complex.ofReal_add, add_mul]
    simp only [frequency, transform, hs,
      integral_add (source_integrable hw A ξ) (source_integrable hv A ξ), mul_add, add_mul]
  have hsum : Integrable (fun y ↦ w y + v y) Q.avg := hw.add hv
  rw [trace_eq_re hsum L ht, trace_eq_re hw L ht, trace_eq_re hv L ht]
  simp_rw [he]
  rw [integral_add (frequency_integrable hw L ht (A,u)) (frequency_integrable hv L ht (A,u)),
    Complex.add_re, mul_add]

theorem Chart.weightedTrace_sub (Q : Chart k m) (hw : Integrable w Q.avg)
    (hv : Integrable v Q.avg) (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.weightedTrace (fun y ↦ w y - v y) L t A u =
      Q.weightedTrace w L t A u - Q.weightedTrace v L t A u := by
  have h := Q.weightedTrace_add hw (hv.const_mul (-1)) L ht A u
  rw [Q.weightedTrace_const_mul] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- A functional for the moment-row lemmas. It agrees with the actual trace on
the entire subspace of integrable weights. Values outside that subspace are
unspecified. -/
theorem Chart.exists_weightedTrace_linearMap (Q : Chart k m) (L : List (Fin m))
    (ht : 0 < t) (A : Mat k m) (u : E m) :
    ∃ T : (Z k m → ℝ) →ₗ[ℝ] ℝ, ∀ w, Integrable w Q.avg → T w = Q.weightedTrace w L t A u := by
  let S : Submodule ℝ (Z k m → ℝ) :=
    { carrier := {f | Integrable f Q.avg}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg ↦ Integrable.add hf hg
      smul_mem' := fun c _ hf ↦ Integrable.const_mul hf c }
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ Q.weightedTrace f L t A u
      map_add' := fun f g ↦ Q.weightedTrace_add f.property g.property L ht A u
      map_smul' := fun c f ↦ Q.weightedTrace_const_mul f c L t A u }
  obtain ⟨T, hT⟩ := F.exists_extend
  exact ⟨T, fun w hw ↦ DFunLike.congr_fun hT (⟨w, hw⟩ : S)⟩

theorem Chart.weightedTrace_sum (Q : Chart k m) {ι : Type*} (S : Finset ι)
    (W : ι → Z k m → ℝ) (hw : ∀ a ∈ S, Integrable (W a) Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.weightedTrace (fun y ↦ ∑ a ∈ S, W a y) L t A u =
      ∑ a ∈ S, Q.weightedTrace (W a) L t A u := by
  obtain ⟨T, hT⟩ := Q.exists_weightedTrace_linearMap L ht A u
  rw [← hT _ (integrable_finsetSum S hw),
    show (fun y ↦ ∑ a ∈ S, W a y) = ∑ a ∈ S, W a by ext y; rw [Finset.sum_apply],
    map_sum]
  exact Finset.sum_congr rfl fun a ha ↦ hT _ (hw a ha)

/-- Coordinate moments remain integrable under compact support. -/
theorem Chart.integrable_coord_mul_of_compact (Q : Chart k m)
    {K : Set (Z k m)} (hK : IsCompact K) (hs : Q.avg Kᶜ = 0)
    (hw : Integrable w Q.avg) (l : Fin k) : Integrable (fun y ↦ y.1 l * w y) Q.avg := by
  have hc : Continuous (fun y : Z k m ↦ y.1 l) :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_fst
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine (hw.norm.const_mul C).mono'
    (hc.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards [show ∀ᵐ y ∂Q.avg, y ∈ K from ae_iff.mpr hs] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

theorem Chart.Valid.integrable_coord_mul {Q : Chart k m} {j : ℕ} {s B M : ℝ}
    (hQ : Q.Valid j s B M) (hw : Integrable w Q.avg) (l : Fin k) :
    Integrable (fun y ↦ y.1 l * w y) Q.avg :=
  Q.integrable_coord_mul_of_compact hQ.compact hQ.avg_on_K hw l

theorem Chart.Valid.integrable_row_mul {Q : Chart k m} {j : ℕ} {s B M : ℝ}
    (hQ : Q.Valid j s B M) (hw : Integrable w Q.avg) (i : Fin m) (H : Mat k m) :
    Integrable (fun y ↦ (∑ l, H i l * y.1 l) * w y) Q.avg := by
  simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun l _ ↦ (hQ.integrable_coord_mul hw l).const_mul (H i l)

/-! ### Differentiation in the output and in the matrix -/

namespace WeightedTrace

variable {Q : Chart k m}

/-- A common majorant justifies the outer integral step in both derivatives. -/
private theorem trace_deriv (hw : Integrable w Q.avg) (hv : Integrable v Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (p : ℝ → Tests k m) (i : Fin m) (s : ℝ)
    (hd : ∀ ξ x, HasDerivAt (fun r ↦ frequency Q w L t (p r) ξ)
      (frequency Q v (i :: L) t (p x) ξ) x) :
    HasDerivAt (fun r ↦ Q.weightedTrace w L t (p r).1 (p r).2)
      (Q.weightedTrace v (i :: L) t (p s).1 (p s).2) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ frequency Q w L t (p r)) (F' := fun r ↦ frequency Q v (i :: L) t (p r))
    (bound := major Q v (i :: L).length t) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun r ↦ (frequency_integrable hw L ht (p r)).aestronglyMeasurable)
    (frequency_integrable hw L ht (p s))
    (frequency_integrable hv (i :: L) ht (p s)).aestronglyMeasurable
    (ae_of_all _ fun ξ r _ ↦ frequency_bound hv (i :: L) t (p r) ξ)
    (major_integrable Q v _ ht) (ae_of_all _ fun ξ r _ ↦ hd ξ r)
  simp_rw [trace_eq_re hw L ht, trace_eq_re hv (i :: L) ht]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h.2).const_mul _

private theorem output_deriv (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (t : ℝ) (A : Mat k m) (u ξ : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ frequency Q w L t (A, u + EuclideanSpace.single i r) ξ)
      (frequency Q w (i :: L) t (A, u + EuclideanSpace.single i s) ξ) s := by
  have hx : HasDerivAt (fun r : ℝ ↦ inner ℝ (u + EuclideanSpace.single i r) ξ) (ξ i) s := by
    simpa only [inner_add_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
      (((hasDerivAt_id' s).mul_const (ξ i)).const_add (inner ℝ u ξ))
  have he := (((hx.ofReal_comp.mul_const Complex.I).cexp.const_mul (symbol L ξ)).mul_const
    (transform Q w A ξ)).mul_const (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)
  convert he using 1
  · rfl
  change Complex.I * (ξ i : ℂ) * symbol L ξ * _ * _ * _ = _
  ring

variable {H : Mat k m}

private def rowWeight (H : Mat k m) (i : Fin m) (w : Z k m → ℝ) (y : Z k m) : ℝ :=
  (∑ l, H i l * y.1 l) * w y

/-- The two minus signs, from the projection and the negative frequency, cancel. -/
private theorem phase_row (A : Mat k m) (y : Z k m) (ξ : E m) (i : Fin m)
    (hH : ∀ j ≠ i, ∀ l, H j l = 0) (r : ℝ) :
    inner ℝ (PA (A + r • H) y) (-ξ) =
      inner ℝ (PA A y) (-ξ) + r * ((∑ l, H i l * y.1 l) * ξ i) := by
  have hs : Matrix.toEuclideanLin H y.1 = EuclideanSpace.single i (∑ l, H i l * y.1 l) := by
    ext j
    change (∑ l, H j l * y.1 l) = _
    by_cases hj : j = i
    · subst j
      simp [EuclideanSpace.single]
    · simp [hH j hj, EuclideanSpace.single, hj]
  unfold PA
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs, ← sub_sub,
    inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
    PiLp.neg_apply]
  ring

private theorem source_deriv (w : Z k m → ℝ) (A : Mat k m) (ξ : E m)
    (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0) (y : Z k m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ source w (A + r • H) ξ y)
      (Complex.I * (ξ i : ℂ) *
        source (rowWeight H i w) (A + s • H) ξ y) s := by
  have hx : HasDerivAt (fun r : ℝ ↦ inner ℝ (PA (A + r • H) y) (-ξ))
      ((∑ l, H i l * y.1 l) * ξ i) s := by
    simp_rw [phase_row A y ξ i hH]
    simpa only [one_mul] using
      (((hasDerivAt_id' s).mul_const ((∑ l, H i l * y.1 l) * ξ i)).const_add
        (inner ℝ (PA A y) (-ξ)))
  convert (hx.ofReal_comp.mul_const Complex.I).cexp.const_mul (w y : ℂ) using 1
  · rfl
  simp only [source, rowWeight, Complex.ofReal_mul]
  ring

private theorem transform_deriv (hw : Integrable w Q.avg) (A : Mat k m) (ξ : E m)
    (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (rowWeight H i w) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ transform Q w (A + r • H) ξ)
      (Complex.I * (ξ i : ℂ) *
        transform Q (rowWeight H i w) (A + s • H) ξ) s := by
  let B := fun r : ℝ ↦ A + r • H
  let v := rowWeight H i w
  let c := Complex.I * (ξ i : ℂ)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ source w (B r) ξ) (F' := fun r y ↦ c * source v (B r) ξ y)
    (bound := fun y ↦ ‖c‖ * ‖v y‖) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun r ↦ (source_integrable hw (B r) ξ).aestronglyMeasurable)
    (source_integrable hw (B s) ξ)
    ((source_integrable hl (B s) ξ).const_mul c).aestronglyMeasurable
    (ae_of_all _ fun y r _ ↦ by rw [norm_mul, source_norm])
    (hl.norm.const_mul ‖c‖) (ae_of_all _ fun y r _ ↦ source_deriv w A ξ i hH y r)
  rw [integral_const_mul] at h
  exact h.2

private theorem matrix_deriv (hw : Integrable w Q.avg) (L : List (Fin m))
    (t : ℝ) (A : Mat k m) (u ξ : E m) (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (rowWeight H i w) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ frequency Q w L t (A + r • H, u) ξ)
      (frequency Q (rowWeight H i w) (i :: L) t (A + s • H, u) ξ) s := by
  have he := ((transform_deriv hw A ξ i hH hl s).const_mul
    (symbol L ξ * Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I))).mul_const
      (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)
  convert he using 1
  · rfl
  change Complex.I * (ξ i : ℂ) * symbol L ξ * _ * _ * _ = _
  ring

end WeightedTrace

/-- An output derivative prepends its coordinate and preserves the source weight. -/
theorem Chart.hasDerivAt_weightedTrace (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.weightedTrace w L t A (u + EuclideanSpace.single i r))
      (Q.weightedTrace w (i :: L) t A (u + EuclideanSpace.single i s)) s :=
  trace_deriv hw hw L ht (fun r ↦ (A, u + EuclideanSpace.single i r)) i s
    (fun ξ ↦ output_deriv Q w L t A u ξ i)

/-- A direction supported in row `i` inserts the dot product of that row
with the horizontal source coordinate. -/
theorem Chart.hasDerivAt_weightedTrace_row (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) (H : Mat k m)
    (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (fun y ↦ (∑ l, H i l * y.1 l) * w y) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.weightedTrace w L t (A + r • H) u)
      (Q.weightedTrace (fun y ↦ (∑ l, H i l * y.1 l) * w y) (i :: L) t (A + s • H) u) s :=
  trace_deriv hw hl L ht (fun r ↦ (A + r • H, u)) i s
    (fun ξ ↦ matrix_deriv hw L t A u ξ i hH hl)

/-- Varying one entry in row `i` differentiates the output in coordinate `i`
and multiplies the source weight by the corresponding horizontal coordinate. -/
theorem Chart.hasDerivAt_weightedTrace_matrix (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.weightedTrace w L t (A + r • Matrix.single i l 1) u)
      (Q.weightedTrace (fun y ↦ y.1 l * w y) (i :: L) t (A + s • Matrix.single i l 1) u) s := by
  let H : Mat k m := Matrix.single i l 1
  have hH : ∀ j ≠ i, ∀ a, H j a = 0 := by
    intro j hj a
    simp [H, Matrix.single, Ne.symm hj]
  have he (y : Z k m) : (∑ a, H i a * y.1 a) = y.1 l := by
    simp [H, Matrix.single, ite_mul]
  have hi : Integrable (fun y ↦ (∑ a, H i a * y.1 a) * w y) Q.avg := by
    simpa only [he] using hl
  simpa only [he] using Q.hasDerivAt_weightedTrace_row hw L ht A u i H hH hi s

theorem Chart.hasDerivAt_weightedTrace_zero (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) :
    HasDerivAt (fun r : ℝ ↦ Q.weightedTrace w L t A (u + EuclideanSpace.single i r))
      (Q.weightedTrace w (i :: L) t A u) 0 := by
  have hz : EuclideanSpace.single i (0 : ℝ) = (0 : E m) := by
    ext j
    simp [EuclideanSpace.single]
  simpa only [hz, add_zero] using Q.hasDerivAt_weightedTrace hw L ht A u i 0

theorem Chart.hasDerivAt_weightedTrace_matrix_zero (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) :
    HasDerivAt (fun r : ℝ ↦ Q.weightedTrace w L t (A + r • Matrix.single i l 1) u)
      (Q.weightedTrace (fun y ↦ y.1 l * w y) (i :: L) t A u) 0 := by
  simpa only [zero_smul, add_zero] using Q.hasDerivAt_weightedTrace_matrix hw L ht A u i l hl 0

theorem Chart.weightedTrace_cons (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) :
    Q.weightedTrace w (i :: L) t A u =
      deriv (fun r : ℝ ↦ Q.weightedTrace w L t A (u + EuclideanSpace.single i r)) 0 :=
  (Q.hasDerivAt_weightedTrace_zero hw L ht A u i).deriv.symm

theorem Chart.deriv_weightedTrace_matrix (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (ht : 0 < t) (A : Mat k m) (u : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) :
    deriv (fun r : ℝ ↦ Q.weightedTrace w L t (A + r • Matrix.single i l 1) u) 0 =
      Q.weightedTrace (fun y ↦ y.1 l * w y) (i :: L) t A u :=
  (Q.hasDerivAt_weightedTrace_matrix_zero hw L ht A u i l hl).deriv

end NullSections
