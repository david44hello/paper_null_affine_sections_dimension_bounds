-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LineEnergy
public import NullSections.LineMoment
public import NullSections.LineSupport
public import NullSections.SplitLines

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineSum

/-! ### Averaging the graph-line estimate over intermediate projections -/

open ProbabilityTheory FlagShear.Plan LineSupport

attribute [local instance] matrixLaw_isFinite

universe u

variable {m h : ℕ}

/-! ### Measurability of the slope average -/

private theorem measurable_band_map {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
    (κ : Kernel Y T) [IsSFiniteKernel κ] {P : Y → T → E m}
    (hp : Measurable (Function.uncurry P)) (n : ℕ) :
    Measurable (fun a ↦ bandSize ((κ a).map (P a)) n) := by
  apply measurable_bandSize
  let F (x ξ : E m) := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have he (p : Y × E m) : charFun ((κ p.1).map (P p.1)) p.2 =
      ∫ y, F (P p.1 y) p.2 ∂κ p.1 := by
    have hP : Measurable (P p.1) := hp.comp measurable_prodMk_left
    have hF : Measurable (fun x ↦ F x p.2) := hc.measurable.comp measurable_prodMk_right
    rw [charFun_apply]
    exact integral_map hP.aemeasurable hF.aestronglyMeasurable
  simp_rw [he]
  have hf : Measurable (fun z : (Y × E m) × T ↦ F (P z.1.1 z.2) z.1.2) :=
    hc.measurable.comp ((hp.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd)
  exact (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight (E m) κ)).measurable

private theorem measurable_project {q d : ℕ} :
    Measurable (fun z : Mat q d × (E d × E q) ↦ FlagShear.project z.1 z.2) :=
  continuous_PA.measurable.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))

private theorem measurable_average {Y : Type} [MeasurableSpace Y]
    (κ : Kernel Y (E m × E (h+1))) [IsSFiniteKernel κ] (n : ℕ) :
    Measurable (fun z : Y × Mat h (m+1) ↦ ∫⁻ v,
      ENNReal.ofReal (bandSize ((projected (κ z.1) z.2).map (FlagShear.project v)) n)
        ∂matrixLaw 1 m 1) := by
  let P (a : (Y × Mat h (m+1)) × Mat 1 m) (y : E m × E (h+1)) :=
    FlagShear.project a.2 (unflag m 1 (FlagShear.project a.1.2 (SplitLines.regroup y)))
  have hp : Measurable (Function.uncurry P) :=
    measurable_project.comp (measurable_fst.snd.prodMk ((unflag m 1).measurable.comp
      (measurable_project.comp (measurable_fst.fst.snd.prodMk
        (SplitLines.continuous_regroup.measurable.comp measurable_snd)))))
  have he (a : (Y × Mat h (m+1)) × Mat 1 m) :
      (projected (κ a.1.1) a.1.2).map (FlagShear.project a.2) = (κ a.1.1).map (P a) := by
    change ((((κ a.1.1).map SplitLines.regroup).map
      (FlagShear.project a.1.2)).map (unflag m 1)).map (FlagShear.project a.2) = _
    have hw := (FlagShear.continuous_project a.1.2).measurable
    have hv := (FlagShear.continuous_project a.2).measurable
    have hu := (unflag m 1).measurable
    rw [Measure.map_map hv hu, Measure.map_map (hv.comp hu) hw,
      Measure.map_map ((hv.comp hu).comp hw) SplitLines.continuous_regroup.measurable]
    rfl
  suffices Measurable (fun a : (Y × Mat h (m+1)) × Mat 1 m ↦
      bandSize ((projected (κ a.1.1) a.1.2).map (FlagShear.project a.2)) n) from
    this.ennreal_ofReal.lintegral_prod_right'
  simp_rw [he]
  exact measurable_band_map
    (Kernel.prodMkRight (Mat 1 m) (Kernel.prodMkRight (Mat h (m+1)) κ)) hp n

variable {X : Type u} [MeasurableSpace X] {ρ : Measure X}
    {μ : X → Measure (E m × E (h+1))} {K H U s : ℝ} {n : ℕ}

/-- Use a bounded kernel on the space of measures. The mass cutoff changes
the input only on an exceptional set, and works for parameter spaces in any universe. -/
private theorem aemeasurable_average (hμ : Measurable μ)
    (hmass : ∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K) (n : ℕ) :
    AEMeasurable (fun z : X × Mat h (m+1) ↦ ∫⁻ v,
      ENNReal.ofReal (bandSize ((projected (μ z.1) z.2).map (FlagShear.project v)) n)
        ∂matrixLaw 1 m 1) (ρ.prod (matrixLaw h (m+1) 2)) := by
  classical
  let S := {ν : Measure (E m × E (h+1)) | ν univ ≤ ENNReal.ofReal K}
  have hS : MeasurableSet S :=
    measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const
  let κ : Kernel (Measure (E m × E (h+1))) (E m × E (h+1)) :=
    ⟨S.indicator id, measurable_id.indicator hS⟩
  have : IsFiniteKernel κ := by
    refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun ν ↦ ?_⟩
    change S.indicator id ν univ ≤ _
    by_cases hν : ν ∈ S
    · rw [indicator_of_mem hν]
      exact hν
    · simp [hν]
  refine ((measurable_average κ n).comp
    ((hμ.comp measurable_fst).prodMk measurable_snd)).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmass] with z hz
  have he : κ (μ z.1) = μ z.1 := indicator_of_mem (s := S) hz id
  simp only [Function.comp_apply, he]

/-! ### The energy after regrouping and projecting -/

private theorem energy_scale {t A : ℝ} (ht : 0 < t)
    (hA : (LineEnergy.boxConst h (m+1)).toReal ≤ A) :
    LineEnergy.boxConst h (m+1) * ENNReal.ofReal (t ^ h) *
        ENNReal.ofReal (K * t ^ (s - (m : ℝ) - (h + 1 : ℝ))) ≤
      ENNReal.ofReal (A * K * t ^ (s - (m + 1 : ℝ))) := by
  have ha := ENNReal.toReal_nonneg.trans hA
  have hb : LineEnergy.boxConst h (m+1) ≤ ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal (LineEnergy.boxConst_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hA)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb bot_le) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show s - (m + 1 : ℝ) = (h : ℝ) + (s - m - (h + 1 : ℝ)) by ring,
    Real.rpow_add ht, Real.rpow_natCast]
  ring

/-- The product lower integral is bounded by the iterated one, so the
energy step requires only the mass and annular bounds on the family. -/
private theorem averaged_energy {A : ℝ} (hA : (LineEnergy.boxConst h (m+1)).toReal ≤ A)
    (hn : 1 ≤ n) (hmass : ∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K)
    (he : (∫⁻ x, ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ side n * ‖ζ‖ ∧
        side n * ‖ζ‖ ≤ LineEnergy.radius m h},
      ENNReal.ofReal (‖charFun ((μ x).map flagCoords) ζ‖ ^ 2) ∂volume ∂ρ) ≤
        ENNReal.ofReal (K * side n ^ (s - (m : ℝ) - (h + 1 : ℝ)))) :
    (∫⁻ z : X × Mat h (m+1), ∫⁻ y, ‖LineKernel.lift (projected (μ z.1) z.2) n y‖ₑ ^ 2
        ∂volume ∂ρ.prod (matrixLaw h (m+1) 2)) ≤
      ENNReal.ofReal (A * K * side n ^ (s - (m + 1 : ℝ))) := by
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ (energy_scale (side_pos n) hA)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he bot_le)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    (LineEnergy.boxConst_ne_top _ _) ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [hmass] with x hx
  have : IsFiniteMeasure (μ x) := ⟨lt_of_le_of_lt hx ENNReal.ofReal_lt_top⟩
  have hb := LineEnergy.volume_square_le ((μ x).map (SplitLines.regroup (h := h))) hn
  rw [annulus_regroup] at hb
  exact hb

/-! ### Uniform bounds on the product space -/

private theorem product_mass (m h : ℕ) (hU : 1 ≤ U) (hρ : ρ univ ≤ ENNReal.ofReal U) :
    ρ.prod (matrixLaw h (m+1) 2) univ ≤ ENNReal.ofReal (U * (2 * 2) ^ ((m+1) * h)) := by
  rw [← univ_prod_univ, Measure.prod_prod, FlagShear.matrixLaw_univ,
    ENNReal.ofReal_mul (zero_le_one.trans hU), ENNReal.ofReal_pow (by norm_num)]
  exact mul_le_mul_of_nonneg_right hρ bot_le

private theorem projected_mass (ν : Measure (E m × E (h+1))) (W : Mat h (m+1)) :
    projected ν W univ = ν univ := by
  change (((ν.map SplitLines.regroup).map (FlagShear.project W)).map (unflag m 1)) univ = _
  rw [Measure.map_apply (unflag m 1).measurable MeasurableSet.univ, preimage_univ,
    Measure.map_apply (FlagShear.continuous_project W).measurable MeasurableSet.univ,
    preimage_univ, Measure.map_apply SplitLines.continuous_regroup.measurable MeasurableSet.univ,
    preimage_univ]

private theorem density_le {A : ℝ} (hd : densityConst h ≤ A) (hK : 1 ≤ K) (hH : 1 ≤ H) :
    ENNReal.ofReal (densityConst h * K ^ h * H) • (volume : Measure (E m × E 1)) ≤
      ENNReal.ofReal (A * K * (K ^ (h - 1) * H)) • volume := by
  have ha := (densityConst_pos h).le.trans hd
  have hk := zero_le_one.trans hK
  have hh := zero_le_one.trans hH
  refine Measure.le_iff.mpr fun T _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * K ^ (h - 1 + 1) * H := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hd (pow_le_pow_right₀ hK (by omega)) (by positivity) ha) hh
    _ = _ := by rw [pow_succ]; ring

/-- First moment over the parameter, the radius-two intermediate box and
the unit slope box. The constant is uniform in the family and the band.
The degree is two for h = 0 and h + 1 for positive h. Finiteness of the
input measures almost everywhere follows from the mass bound. -/
theorem first_moment (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m) (h : ℕ)
    (s : ℝ) {ε U : ℝ} (hε : 0 < ε) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [MeasurableSpace X] (ρ : Measure X),
      ρ univ ≤ ENNReal.ofReal U →
      ∀ (K H : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ H → 1 ≤ n →
      ∀ μ : X → Measure (E m × E (h+1)), Measurable μ →
        (∀ᵐ x ∂ρ, μ x ≤ ENNReal.ofReal H • volume) →
        (∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K) →
        (∀ᵐ x ∂ρ, ∀ᵐ y ∂μ x, ‖flagCoords y‖ ≤ K) →
        (∫⁻ x, ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ side n * ‖ζ‖ ∧
            side n * ‖ζ‖ ≤ LineEnergy.radius m h},
          ENNReal.ofReal (‖charFun ((μ x).map flagCoords) ζ‖ ^ 2) ∂volume ∂ρ) ≤
            ENNReal.ofReal (K * side n ^ (s - (m : ℝ) - (h + 1 : ℝ))) →
        (∫⁻ x, ∫⁻ W : Mat h (m+1), ∫⁻ v,
          ENNReal.ofReal (bandSize ((projected (μ x) W).map (FlagShear.project v)) n)
            ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 ∂ρ) ≤
          ENNReal.ofReal (C * K ^ (2 + (h - 1)) * H *
            side n ^ ((s - (m + 1 : ℝ) - ε) / (m + 1 : ℝ))) := by
  let A := max (supportConst m h) (max (densityConst h) (LineEnergy.boxConst h (m+1)).toReal)
  have hsA : supportConst m h ≤ A := le_max_left _ _
  have hdA : densityConst h ≤ A := le_max_of_le_right (le_max_left _ _)
  have heA : (LineEnergy.boxConst h (m+1)).toReal ≤ A := le_max_of_le_right (le_max_right _ _)
  have hA := (one_le_supportConst m h).trans hsA
  have ha := zero_lt_one.trans_le hA
  have hU' : 1 ≤ U * (2 * 2) ^ ((m+1) * h) :=
    one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ (by norm_num))
  obtain ⟨C, hC, hc⟩ := LineMoment.first_moment.{u} wave hm s hε hU'
  refine ⟨C * A ^ 2, by positivity, ?_⟩
  intro X _ ρ hρ K H n hK hH hn μ hμ hd hmass hs he
  let ν := fun z : X × Mat h (m+1) ↦ projected (μ z.1) z.2
  have hk := zero_le_one.trans hK
  have hbox : ∀ᵐ W ∂matrixLaw h (m+1) 2, W ∈ matBox h (m+1) 2 :=
    ae_iff.mpr (matrixLaw_compl_matBox _ _ _)
  have hd' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2),
      ν z ≤ ENNReal.ofReal (A * K * (K ^ (h - 1) * H)) • volume := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hdz hsz
    exact (projected_le hdz hsz hk z.2).trans (density_le hdA hK hH)
  have hm' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ν z univ ≤ ENNReal.ofReal (A * K) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmass] with z hz
    exact (projected_mass _ _).le.trans (hz.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hk hA)))
  have hs' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ∀ᵐ y ∂ν z, ‖flagCoords y‖ ≤ A * K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hbox] with z hsz hz
    exact (ae_projected hsz hz).mono fun _ hy ↦ hy.trans (mul_le_mul_of_nonneg_right hsA hk)
  have hb := hc _ (product_mass m h hU hρ) (A * K) (K ^ (h - 1) * H) n
    (one_le_mul_of_one_le_of_one_le hA hK)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hH) hn ν hd' hm' hs'
    (averaged_energy heA hn hmass he)
  rw [lintegral_prod _ (aemeasurable_average hμ hmass n)] at hb
  refine hb.trans_eq ?_
  congr 1
  rw [pow_add]
  ring

end NullSections.LineSum
