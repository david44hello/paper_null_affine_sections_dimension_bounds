-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FixedModel
public import NullSections.GlobalPower
public import NullSections.SingularMiddle

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear
open Plan
variable {k m q j l : ℕ} {B s θ z M R K : ℝ} {P : Chart k m}
attribute [local instance] matrixLaw_isFinite

/-- The first moment on the fixed component. Its constants may depend on
the component, but never on a subsequent restriction or the cap height. -/
theorem component_fine (c : Component P q B θ) (wave : Tube.WaveKakeya (m+1))
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hB : 0 < B) (hM : 0 < M)
    (p : DeepParams m q s z θ) (hl : (s-(m+(q:ℝ)))/2 < (l:ℝ)) (hR : 1 ≤ R) (hK : 0 ≤ K) :
    FineOn c j s M R K l p.kappa := by
  have hD : 1 ≤ B+q := by linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  obtain ⟨A,hA,hpow⟩ := graph_power (j := j) (B := B) wave hk hm hq hM hD p hl hR hK
  obtain ⟨C,hC,hfine⟩ := singular_first_of_power (B := B) k m q j l p hk hm c.gap.le
    hD hM hR c.hE c.hL c.ν c.balls hA.le
  refine ⟨C,hC,?_⟩
  intro Q e H J n hv hsub hmass hH hn hprof
  exact hfine Q (c.rebase e) H J n K c.law hv hsub hH hprof
    (hpow Q H J n hv hsub hmass hH hn hprof)

/-- Assemble actual band models, keeping the choice of the slice fixed. -/
theorem component_models (c : Component P q B θ) (wave : Tube.WaveKakeya (m+1))
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hB : 0 < B) (hM : 0 < M)
    (p : DeepParams m q s z θ) (hl : (s-(m+(q:ℝ)))/2 < (l:ℝ)) (hR : 1 ≤ R) (hK : 0 ≤ K) :
    UniformModels c j M R K l p := by
  have hs := p.dim_lt_s
  have hU := (mul_pos c.hL c.hE).le
  have hD : 0 < B+q := by positivity
  obtain ⟨lam,hlam,ht,N,hN,hz⟩ := c.parameters z
  obtain ⟨C,hC,hmodel⟩ := singular_model_bound k m q B (B+q) c.E c.L R M p hlam ht hN hz
  obtain ⟨A,hA,ha⟩ := center_norm_bound k m q (B+q) hs (ENNReal.ofReal (c.L*c.E))
    ENNReal.ofReal_ne_top hM.le
  obtain ⟨T,hT,hfine⟩ := component_fine (j := j) c wave hk hm hq hB hM p hl hR hK
  let W := A * (Real.sqrt (M*(c.L*c.E)) * (CapIncrement.majorNormConst (m+q) l * K *
    dyadicPowerConst ((s-(m+(q:ℝ)))/2)))
  let V := max (max C T) (max W (gainFactor (m+q) l * K))
  have hCV : C ≤ V := (le_max_left _ _).trans (le_max_left _ _)
  have hTV : T ≤ V := (le_max_right _ _).trans (le_max_left _ _)
  have hWV : W ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨V,hT.trans hTV,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro Q J hξ hv hsub hlaw hm' hprof hG
  let a := c.rebase hξ
  have hcenter : a.CenterBound (B+q) (ENNReal.ofReal (c.L*c.E)) := c.centers
  obtain ⟨hg,hg'⟩ := ha Q a B j hcenter hv hlaw
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) hD hv hM.le hs
  refine hmodel c.ν c.balls Q a hprof hG hfin c.law hv hsub hM.le hlaw hm' hU hcenter
    hg hg' l V hCV hWV ?_
  intro n hn
  have ht := side_pos J
  have ht' := side_pos n
  exact (hfine Q hξ _ (p.L * J) n hv hsub hm' (one_le_deep_height m J) hn hprof).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hTV (by positivity)))

/-- The same translated maximal inequality suffices in the singular chart.
The slicing input is used only when selecting the component. -/
theorem singular_zero (hm : 1 ≤ m) (hj : 1 ≤ j) (wave : Tube.WaveKakeya (m+1)) :
    SingularZero k m j := by
  intro P q s θ B M hjq hqk hs hθ hθq hθs hB hM hv _ c z hz
  have hk : 1 ≤ k := by omega
  have hq : 1 ≤ q := by omega
  obtain ⟨M',hc⟩ := single_common (le_trans (by positivity) hs.le) hM hv
  obtain ⟨p⟩ := exists_deepParams (z := z) hs hθ.le hθq hθs (by linarith)
  obtain ⟨l,hl⟩ := exists_nat_gt ((z-(m+(q:ℝ)))/2)
  have hlo : (s-(m+(q:ℝ)))/2 < l := by linarith [show (0:ℝ) ≤ m by positivity]
  have hmodels := fun (R K : ℝ) (hr : 1 ≤ R) (hK : 0 ≤ K) ↦
    component_models (j := j) c wave hk hm hq hB hc.pos p hlo hr hK
  exact deep_zero_of_bands (fixed_construction hk hm hB c hc p l hl hmodels)
    hjq hc.pos hc.valid

end FlagShear

end NullSections
