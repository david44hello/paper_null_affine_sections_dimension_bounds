-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SingularZero

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace FlagShear

open Plan
variable {k m j q : ℕ} {P : Chart k m} {s θ B M : ℝ}
attribute [local instance] matrixLaw_isFinite

/-- Choose the losses before the depths, so the fine exponent can be made
as small as required while retaining the matching and tail estimates. -/
private theorem exists_deepParams_small {z δ : ℝ} (hs : (m : ℝ) + q < s)
    (hθ : 0 ≤ θ) (hθq : θ < q) (hθs : θ < s - m - 1)
    (hz : 2 * (m : ℝ) + q < z) (hδ : 0 < δ) :
    ∃ p : DeepParams m q s z θ, p.kappa ≤ δ := by
  let r := (m : ℝ) + 1
  let d := (m : ℝ) + q
  have hr : 0 < r := by unfold r; positivity
  have hsd : 0 < s - d := sub_pos.mpr hs
  have ht : 0 < θ + 1 := by linarith
  obtain ⟨lam, hlam, hsmall⟩ := exists_between
    (lt_min (div_pos (show 0 < s - r - θ by unfold r; linarith) ht) hδ)
  obtain ⟨hl, hbound⟩ := lt_min_iff.mp hsmall
  have hgap : 0 < s - r - lam - (1 + lam) * θ := by
    linarith [(lt_div_iff₀ ht).mp hl]
  let κ := singularKappa s r lam lam θ
  have hκ : 0 < κ := singularKappa_pos hr hlam hgap
  have hκlam : κ ≤ lam := min_le_right _ _
  obtain ⟨G, hG⟩ := exists_nat_gt (max 2 (((m : ℝ) + 6) / κ))
  obtain ⟨hG₂, hfine⟩ := max_lt_iff.mp hG
  obtain ⟨L, hL⟩ := exists_nat_gt (max (G : ℝ) (G * (z - d) / (s - d)))
  obtain ⟨hGL, hmatch⟩ := max_lt_iff.mp hL
  exact ⟨⟨lam, lam, G, L, deep_alpha_pos hθq hz, hlam, hlam, hgap,
    by exact_mod_cast hG₂, by exact_mod_cast hGL, (div_lt_iff₀ hκ).mp hfine,
    (div_lt_iff₀ hsd).mp hmatch, hs, by linarith⟩, hκlam.trans hbound.le⟩

/-- Combine the supplied fine estimate with the middle bands and the loss
bound, using one constant for every restriction of the chart. -/
private theorem component_models_of_fine {z R K : ℝ} {l : ℕ} {c : Component P q B θ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hB : 0 < B) (hM : 0 < M)
    (p : DeepParams m q s z θ) (hf : FineOn c j s M R K l p.kappa) :
    UniformModels c j M R K l p := by
  have hs := p.dim_lt_s
  have hU := (mul_pos c.hL c.hE).le
  have hD : 0 < B+q := by positivity
  obtain ⟨lam, hlam, ht, N, hN, hz⟩ := c.parameters z
  obtain ⟨C, _, hmodel⟩ := singular_model_bound k m q B (B+q) c.E c.L R M p hlam ht hN hz
  obtain ⟨A, _, ha⟩ := center_norm_bound k m q (B+q) hs (ENNReal.ofReal (c.L*c.E))
    ENNReal.ofReal_ne_top hM.le
  obtain ⟨T, hT, hfine⟩ := hf
  let W := A * (Real.sqrt (M*(c.L*c.E)) * (CapIncrement.majorNormConst (m+q) l * K *
    dyadicPowerConst ((s-(m+(q:ℝ)))/2)))
  let V := max (max C T) (max W (gainFactor (m+q) l * K))
  have hCV : C ≤ V := (le_max_left _ _).trans (le_max_left _ _)
  have hTV : T ≤ V := (le_max_right _ _).trans (le_max_left _ _)
  have hWV : W ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨V, hT.trans hTV, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro Q J hξ hv hsub hlaw hmass hprof hG
  let a := c.rebase hξ
  have hcenter : a.CenterBound (B+q) (ENNReal.ofReal (c.L*c.E)) := c.centers
  obtain ⟨hg, hg'⟩ := ha Q a B j hcenter hv hlaw
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) hD hv hM.le hs
  refine hmodel c.ν c.balls Q a hprof hG hfin c.law hv hsub hM.le hlaw hmass hU hcenter
    hg hg' l V hCV hWV ?_
  intro n hn
  have ht := side_pos J
  have ht' := side_pos n
  exact (hfine Q hξ _ (p.L * J) n hv hsub hmass (one_le_deep_height m J) hn hprof).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hTV (by positivity)))

/-- A direct fine-band estimate up to half the dimension gap suffices for
deep vanishing on the single chart. -/
theorem zero_of_direct_fine (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hjq : j ≤ q)
    (hs : (m:ℝ)+q < s) (hθ : 0 < θ) (hθq : θ < q) (hgap : θ < s-2*m)
    (hB : 0 < B) (hM : 0 < M) (hv : P.Valid j s B M) (c : Component P q B θ)
    (hf : ∀ {z N : ℝ}, 0 < N → ∀ (p : DeepParams m q s z θ) (l : ℕ),
      (s-(m+(q:ℝ)))/2 < (l:ℝ) → 2*p.kappa ≤ s - 2*m - θ →
      ∀ (R K : ℝ), 1 ≤ R → 0 ≤ K → FineOn c j s N R K l p.kappa) :
    ∀ z : ℝ, s+m ≤ z → DeepZero (singleChart P) z := by
  intro z hz
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨N, hc⟩ := single_common (le_trans (by positivity) hs.le) hM hv
  obtain ⟨p, hκ⟩ := exists_deepParams_small (z := z) (δ := (s - 2*m - θ)/2)
    hs hθ.le hθq (by linarith) (by linarith) (by linarith)
  have hκ' : 2*p.kappa ≤ s - 2*m - θ := by linarith
  obtain ⟨l, hl⟩ := exists_nat_gt ((z-(m+(q:ℝ)))/2)
  have hlo : (s-(m+(q:ℝ)))/2 < l := by linarith
  refine deep_zero_of_bands (fixed_construction hk hm hB c hc p l hl ?_) hjq hc.pos hc.valid
  intro R K hR hK
  exact component_models_of_fine hk hq hB hc.pos p (hf hc.pos p l hlo hκ' R K hR hK)

end FlagShear

end NullSections
