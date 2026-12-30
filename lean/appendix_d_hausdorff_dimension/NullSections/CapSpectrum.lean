-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Fourier square estimates for one physical cap increment -/

namespace CapSpectrum

open scoped FourierTransform

variable {d : ℕ}

/-- The positive phase and angular frequency used in `MeasureTheory.charFun`. -/
def transform (g : E d → ℝ) (ξ : E d) : ℂ :=
  ∫ x, (g x : ℂ) * Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)

private theorem continuous_fourier {f : E d → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

open scoped ContDiff in
/-- Identify the pointwise Fourier integral with the L² isometry by testing
against smooth compactly supported functions. -/
private theorem fourier_ae {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure (E d))) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_fourier hf).locallyIntegrable
  intro u hu huc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ u) := huc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let φ := hc.toSchwartzMap hs
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) φ := by simp [φ]
    _ = ∫ x, 𝓕 φ x • (h₂.toLp f) x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, 𝓕 φ x • f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E d))
        Real.continuous_fourierChar continuous_inner φ.integrable hf
    _ = _ := by simp [φ]

private theorem fourier_sq {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let F := h₂.toLp f
  calc
    _ = ∫ ξ, ‖(𝓕 F) ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [fourier_ae hf h₂] with ξ hξ
      rw [← hξ]
    _ = ∫ x, ‖F x‖ ^ 2 := by
      apply Complex.ofRealLI.injective
      have h := Lp.inner_fourier_eq F F
      rw [L2.inner_def, L2.inner_def] at h
      simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [← hx]

theorem transform_eq_fourier (g : E d → ℝ) (ξ : E d) :
    transform g ξ = 𝓕 (fun x ↦ (g x : ℂ)) ((-2 * Real.pi)⁻¹ • ξ) := by
  rw [transform, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, mul_inv_cancel_left₀ (by positivity : -2 * Real.pi ≠ 0),
    smul_eq_mul, mul_comm]

theorem continuous_transform {g : E d → ℝ} (h₁ : Integrable g) : Continuous (transform g) := by
  rw [funext (transform_eq_fourier g)]
  exact (continuous_fourier h₁.ofReal).comp
    (show Continuous (fun ξ : E d ↦ (-2 * Real.pi)⁻¹ • ξ) by fun_prop)

theorem memLp_transform {g : E d → ℝ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    MemLp (transform g) 2 := by
  let f (x : E d) := (g x : ℂ)
  have hf : MemLp f 2 := h₂.ofReal
  have hF : MemLp (𝓕 f) 2 :=
    (Lp.memLp (𝓕 (hf.toLp f))).ae_eq (fourier_ae h₁.ofReal hf)
  apply (memLp_two_iff_integrable_sq_norm (continuous_transform h₁).aestronglyMeasurable).mpr
  simp_rw [transform_eq_fourier]
  exact hF.norm.integrable_sq.comp_smul (by positivity)

/-- Plancherel in angular frequency, with no normalization in the integral. -/
theorem integral_norm_sq {g : E d → ℝ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    (∫ ξ, ‖transform g ξ‖ ^ 2) = (2 * Real.pi) ^ d * ∫ x, ‖g x‖ ^ 2 := by
  simp_rw [transform_eq_fourier]
  rw [Measure.integral_comp_inv_smul volume (fun y ↦ ‖𝓕 (fun x ↦ (g x : ℂ)) y‖ ^ 2),
    fourier_sq (f := fun x ↦ (g x : ℂ)) h₁.ofReal h₂.ofReal, smul_eq_mul, abs_pow]
  simp [abs_mul, abs_of_pos Real.pi_pos]

/-- The pure derivative of order `n` in the `j`-th coordinate direction. -/
def coordDeriv (g : E d → ℝ) (j : Fin d) (n : ℕ) (x : E d) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)) 0

@[simp] theorem coordDeriv_zero (g : E d → ℝ) (j : Fin d) : coordDeriv g j 0 = g := by
  funext x
  simp [coordDeriv]

private theorem coordDeriv_line {g : E d → ℝ} {j : Fin d} {n l : ℕ} (hn : n < l)
    (x : E d) (hs : ContDiff ℝ l (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1))) :
    HasLineDerivAt ℝ (coordDeriv g j n) (coordDeriv g j (n + 1) x) x
      (EuclideanSpace.single j 1) := by
  let v : E d := EuclideanSpace.single j 1
  let F (t : ℝ) := g (x + t • v)
  have hshift : (fun t : ℝ ↦ coordDeriv g j n (x + t • v)) = iteratedDeriv n F := by
    funext t
    simpa only [F, v, add_smul, ← add_assoc, add_zero, coordDeriv] using
      congrFun (iteratedDeriv_comp_const_add n F t) 0
  change HasDerivAt (fun t : ℝ ↦ coordDeriv g j n (x + t • v)) (iteratedDeriv (n + 1) F 0) 0
  rw [hshift, iteratedDeriv_succ]
  exact (hs.differentiable_iteratedDeriv n (by exact_mod_cast hn) 0).hasDerivAt

private theorem transform_lineDeriv {g g' : E d → ℝ} {v : E d}
    (hg : Integrable g) (hg' : Integrable g')
    (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v) (ξ : E d) :
    transform g' ξ = transform g ξ * (-((inner ℝ v ξ : ℂ) * Complex.I)) := by
  let P (x : E d) := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)
  let c := (inner ℝ v ξ : ℂ) * Complex.I
  have hP (x : E d) : HasLineDerivAt ℝ P (P x * c) x v := by
    have hh : HasDerivAt (fun t : ℝ ↦ inner ℝ (x + t • v) ξ) (inner ℝ v ξ) 0 := by
      simpa [inner_add_left, real_inner_smul_left] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (inner ℝ v ξ)).const_add (inner ℝ x ξ)
    simpa [HasLineDerivAt, P, c] using (hh.ofReal_comp.mul_const Complex.I).cexp
  have hi {u : E d → ℝ} (hu : Integrable u) : Integrable (fun x ↦ (u x : ℂ) * P x) :=
    hu.ofReal.mul_bdd (c := 1) (show Continuous P by unfold P; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have h : (∫ x, (g x : ℂ) * (P x * c)) = - ∫ x, (g' x : ℂ) * P x := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (v := v) (f := fun x ↦ (g x : ℂ))
      (f' := fun x ↦ (g' x : ℂ)) (g := P) (g' := fun x ↦ P x * c)
      (hi hg') ?_ (hi hg) (fun x _ ↦ ?_) (fun x _ ↦ hP x)
    · simpa [mul_assoc] using (hi hg).mul_const c
    · exact HasDerivAt.ofReal_comp (hd x)
  simp_rw [← mul_assoc] at h
  rw [integral_mul_const] at h
  change (∫ x, (g' x : ℂ) * P x) = (∫ x, (g x : ℂ) * P x) * -c
  rw [mul_neg, h, neg_neg]

/-- Integration by parts along one coordinate. No mixed derivatives are needed. -/
theorem transform_coordDeriv {g : E d → ℝ} {j : Fin d} {l : ℕ}
    (hs : ∀ x, ContDiff ℝ l (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)))
    (hi : ∀ n ≤ l, Integrable (coordDeriv g j n)) (ξ : E d) :
    transform (coordDeriv g j l) ξ = transform g ξ * (-(ξ j : ℂ) * Complex.I) ^ l := by
  suffices ∀ n ≤ l, transform (coordDeriv g j n) ξ =
      transform g ξ * (-(ξ j : ℂ) * Complex.I) ^ n from this l le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' := Nat.le_of_succ_le hn
    rw [transform_lineDeriv (hi n hn') (hi (n + 1) hn)
      (fun x ↦ coordDeriv_line hn x (hs x)), ih hn', pow_succ, ← mul_assoc,
      EuclideanSpace.inner_single_left]
    simp

private theorem norm_pow_le {l : ℕ} (hd : 0 < d ∨ 0 < l) (ξ : E d) :
    ‖ξ‖ ^ (2 * l) ≤ (d : ℝ) ^ (l - 1) * ∑ j, (‖ξ j‖ ^ 2) ^ l := by
  rw [pow_mul, EuclideanSpace.norm_sq_eq]
  cases l with
  | zero =>
    have h : 1 ≤ d := hd.resolve_right (lt_irrefl _)
    simpa using (show (1 : ℝ) ≤ d by exact_mod_cast h)
  | succ n =>
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
      (p := ((n + 1 : ℕ) : ℝ)) (f := fun j ↦ ‖ξ j‖ ^ 2) (by simp) (fun _ _ ↦ sq_nonneg _)
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = n by simp] at h
    simpa only [Real.rpow_natCast, Nat.succ_sub_one, Finset.card_univ, Fintype.card_fin] using h

private theorem weighted_le {g : E d → ℝ} {l : ℕ} (hd : 0 < d ∨ 0 < l)
    (hs : ∀ (j : Fin d) x, ContDiff ℝ l (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)))
    (hi : ∀ j n, n ≤ l → Integrable (coordDeriv g j n)) (ξ : E d) :
    ‖ξ‖ ^ (2 * l) * ‖transform g ξ‖ ^ 2 ≤
      (d : ℝ) ^ (l - 1) * ∑ j, ‖transform (coordDeriv g j l) ξ‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (norm_pow_le hd ξ) (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transform_coordDeriv (hs j) (hi j), norm_mul, norm_pow, norm_mul, norm_neg,
    Complex.norm_real, Complex.norm_I, mul_one, mul_pow, ← pow_mul, Nat.mul_comm 2 l,
    pow_mul, mul_comm]

/-- The weighted square is integrable, with the sharp dimension factor for
positive order. At order zero the coordinate sum needs a nonempty index set.
Only the top derivatives need L² bounds, and order zero in `hi` means `g` itself. -/
theorem weighted_sq {g : E d → ℝ} {l : ℕ} (hd : 0 < d ∨ 0 < l)
    (hs : ∀ (j : Fin d) x, ContDiff ℝ l (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)))
    (hi : ∀ j n, n ≤ l → Integrable (coordDeriv g j n))
    (h₂ : ∀ j, MemLp (coordDeriv g j l) 2) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (2 * l) * ‖transform g ξ‖ ^ 2) ∧
    (∫ ξ, ‖ξ‖ ^ (2 * l) * ‖transform g ξ‖ ^ 2) ≤
      (d : ℝ) ^ (l - 1) * (2 * Real.pi) ^ d * ∑ j, ∫ x, ‖coordDeriv g j l x‖ ^ 2 := by
  have hc : Continuous (transform g) := by
    rcases isEmpty_or_nonempty (Fin d) with he | hj
    · exact continuous_of_discreteTopology
    · exact continuous_transform (by simpa using hi hj.some 0 (Nat.zero_le l))
  let S (j : Fin d) (ξ : E d) := ‖transform (coordDeriv g j l) ξ‖ ^ 2
  have hS : ∀ j ∈ Finset.univ, Integrable (S j) :=
    fun j _ ↦ (memLp_transform (hi j l le_rfl) (h₂ j)).norm.integrable_sq
  have hsum := (integrable_finsetSum Finset.univ hS).const_mul ((d : ℝ) ^ (l - 1))
  have hw : Integrable (fun ξ ↦ ‖ξ‖ ^ (2 * l) * ‖transform g ξ‖ ^ 2) := by
    refine hsum.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact weighted_le hd hs hi ξ
  refine ⟨hw, (integral_mono hw hsum (weighted_le hd hs hi)).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ hS, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ integral_norm_sq (hi j l le_rfl) (h₂ j)

/-- The same estimate with the weight inside the square, as in `SpectralPieces`. -/
theorem weighted_sq_rpow {g : E d → ℝ} {l : ℕ} (hd : 0 < d ∨ 0 < l)
    (hs : ∀ (j : Fin d) x, ContDiff ℝ l (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)))
    (hi : ∀ j n, n ≤ l → Integrable (coordDeriv g j n))
    (h₂ : ∀ j, MemLp (coordDeriv g j l) 2) :
    Integrable (fun ξ ↦ (‖ξ‖ ^ (l : ℝ) * ‖transform g ξ‖) ^ 2) ∧
    (∫ ξ, (‖ξ‖ ^ (l : ℝ) * ‖transform g ξ‖) ^ 2) ≤
      (d : ℝ) ^ (l - 1) * (2 * Real.pi) ^ d * ∑ j, ∫ x, ‖coordDeriv g j l x‖ ^ 2 := by
  simpa only [Real.rpow_natCast, mul_pow, ← pow_mul, Nat.mul_comm l 2] using
    weighted_sq hd hs hi h₂

end CapSpectrum

end NullSections
