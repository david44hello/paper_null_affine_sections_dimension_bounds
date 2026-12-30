-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q} {hq : q ≤ k}

private theorem measurable_flag_dilate {α : Type*} [MeasurableSpace α]
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ)
    {u v : α → E m} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun p => ENNReal.ofReal (dilate m ψ (side n) (u p - v p))) := by
  unfold dilate
  apply Measurable.ennreal_ofReal
  exact measurable_const.mul (hs.1.continuous.measurable.comp
    ((hu.sub hv).const_smul (side n)⁻¹))

private theorem flag_integral_fst (τ : Measure (E m × E q))
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ) (u : E m) :
    (∫⁻ v, ENNReal.ofReal (dilate m ψ (side n) (u - v)) ∂τ.map Prod.fst) =
      flagValue ψ n u τ := by
  have hv : Measurable (fun v : E m => ENNReal.ofReal (dilate m ψ (side n) (u - v))) :=
    measurable_flag_dilate hs n (u := fun _ => u) (v := id) measurable_const measurable_id
  exact lintegral_map hv measurable_fst

/-- Pull the two output measures back to the spatial sample and the flag. -/
private theorem smoothPair_eq_flag_integral (P : Chart k m) (A : Mat k m)
    {τ : Measure (E m × E q)} (_hτ : IsFiniteMeasure τ)
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ) :
    smoothPair (τ.map Prod.fst) (P.out A) ψ n =
      ∫⁻ x, flagValue ψ n (PA A x) τ ∂P.σ A := by
  have hφ := measurable_flag_dilate hs n (α := E m × E m) measurable_fst measurable_snd
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hval : Measurable (fun u => flagValue ψ n u τ) := by
    simp_rw [← flag_integral_fst τ hs n]
    exact hφ.lintegral_prod_right' (ν := τ.map Prod.fst)
  unfold smoothPair
  simp_rw [flag_integral_fst τ hs n]
  exact lintegral_map hval hPA

-- Both proofs use only the measurability on samples in hmeas. They do not use ht.
/-- The flag pairing is the iterated integral over the matrix and the frame of the smooth pairing
between the output of the truncation and the individual output measure. -/
theorem flag_pair_iterated (ht : Truncations P hq T)
    (finite : ∀ r A U, IsFiniteMeasure (T r A U))
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (M n : ℕ)
    (hmeas : Measurable (fun ω : Draw k m =>
      flagValue ψ n (PA ω.1.1 ω.1.2) (T M ω.1.1 ω.2))) :
    flagPair P T ψ M n = ∫⁻ A, ∫⁻ U,
      smoothPair ((T M A U).map Prod.fst) (P.out A) ψ n ∂frameLaw k ∂P.ξ := by
  clear ht
  rw [flagPair, draws, lintegral_prod _ hmeas.aemeasurable, Chart.joint,
    lintegral_jointSpatialMeasure P.ξ P.σ (hmeas.lintegral_prod_right' (ν := frameLaw k))]
  congr 1
  funext A
  have hA : Measurable (fun p : Z k m × Ortho k =>
      flagValue ψ n (PA A p.1) (T M A p.2)) :=
    hmeas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hA.aemeasurable]
  congr 1
  funext U
  exact (smoothPair_eq_flag_integral P A (finite M A U) hs n).symm

/-- The smooth pairing in flag_pair_iterated is measurable in the matrix and the frame. -/
theorem measurable_smooth_pair (ht : Truncations P hq T)
    (finite : ∀ r A U, IsFiniteMeasure (T r A U))
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (M n : ℕ)
    (hmeas : Measurable (fun ω : Draw k m =>
      flagValue ψ n (PA ω.1.1 ω.1.2) (T M ω.1.1 ω.2))) :
    Measurable (fun t : Mat k m × Ortho k =>
      smoothPair ((T M t.1 t.2).map Prod.fst) (P.out t.1) ψ n) := by
  clear ht
  have h : Measurable (fun p : (Mat k m × Ortho k) × Z k m =>
      flagValue ψ n (PA p.1.1 p.2) (T M p.1.1 p.1.2)) :=
    hmeas.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  simp_rw [smoothPair_eq_flag_integral P _ (finite M _ _) hs n]
  exact h.lintegral_kernel_prod_right'
    (κ := P.σ.comap (fun t : Mat k m × Ortho k => t.1) measurable_fst)

end NullSections
