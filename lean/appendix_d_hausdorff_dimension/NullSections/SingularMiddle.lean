-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CapModel
public import NullSections.GraphMiddle
public import NullSections.SingSquare

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

namespace FlagShear.Plan

attribute [local instance] matrixLaw_isFinite

/-- At depth zero the remainder has weight one, so the mass estimate can
be absorbed into the coefficient of the positive-frequency estimate. -/
private theorem square_including_zero {k m q n : ℕ} {Q : Chart k m} {a : Plan Q.ξ q}
    {f : Envelope k m q} {H M X W z θ : ℝ} (hM : 0 ≤ M) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (hlaw : Q.ξ univ ≤ ENNReal.ofReal M) (hmass : Q.mass ≤ ENNReal.ofReal (M*M))
    (ho : ∀ᵐ t ∂a.law, output Q H f t univ ≤ Q.avg univ)
    (hpos : 0 < n →
      (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
        ENNReal.ofReal (X * (side n ^ ((q:ℝ)-θ) * W + side n ^ (z-θ-m)))) :
    (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
      ENNReal.ofReal ((X + lowSquare m M) *
        (side n ^ ((q:ℝ)-θ) * W + side n ^ (z-θ-m))) := by
  have hlow := lowSquare_nonneg m hM
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (zero_square hM hlaw hmass ho).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show side 0 = 1 by simp [side], Real.one_rpow, Real.one_rpow, one_mul]
    exact (le_add_of_nonneg_left hX).trans
      (le_mul_of_one_le_right (add_nonneg hX hlow) (le_add_of_nonneg_left hW))
  have ht := side_pos n
  exact (hpos hn).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlow) (by positivity)))

/-- Complete the bands for singular conditional laws. The middle coefficient
is chosen before the kernel, chart, plan, record depth and envelope. The
fine-band expectation is supplied separately. -/
theorem singular_model_bound (k m q : ℕ) (B D E L R M : ℝ) {s z θ θ₀ lam : ℝ}
    (p : DeepParams m q s z θ) (hlam : 0 < lam) (hθ : (1 + lam) * θ₀ ≤ θ)
    {N : ℕ} (hN : 1 ≤ N) (hz : z - θ ≤ 2 * (N : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Kernel (Centers k m q) (Mat q m)) [IsFiniteKernel κ],
      (∀ᵐ w ∂centerLaw k m q D, κ w univ ≤ ENNReal.ofReal E ∧
        AllScaleBallBound (κ w) ((m : ℝ) * q - θ₀) E ∧ ∀ᵐ U ∂κ w, U ∈ matBox q m 1) →
      ∀ (Q : Chart k m) (a : Plan Q.ξ q) {j J : ℕ} {K A : ℝ},
        Profile Q q D s K (p.L * J) → 1 ≤ p.G * J →
        (∀ᵐ w ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg w) ≠ ∞) →
        a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q D) κ →
        Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R → 0 ≤ M →
        Q.ξ univ ≤ ENNReal.ofReal M → Q.mass ≤ ENNReal.ofReal (M*M) →
        0 ≤ L*E → a.CenterBound D (ENNReal.ofReal (L*E)) →
        MemLp (pull (src Q q)) 2 (jointLaw Q a) →
        lpNorm (pull (src Q q)) 2 (jointLaw Q a) ≤ A →
        ∀ (l : ℕ) (V : ℝ), C ≤ V →
        A * (Real.sqrt (M*(L*E)) * (CapIncrement.majorNormConst (m+q) l * K *
          dyadicPowerConst ((s-(m+(q:ℝ)))/2))) ≤ V →
        (∀ n, 1 ≤ n →
          (∫⁻ w, ENNReal.ofReal (bandSize (output Q (side J ^ (-(m:ℝ)-3))
            (fullEnv Q q l) w.1) n) ∂samples Q a) ≤
          ENNReal.ofReal (V * (side J ^ (-(m:ℝ)-3) * side n ^ p.kappa))) →
        ∃ F : Resolution Q q, BandBounds F p M V J (recordSquare Q q s K l (p.L*J)) := by
  obtain ⟨X,hX,hsing⟩ := singular_output_square_le k m q D E L M R hlam hθ hN hz
  let C := max 1 (middleConst m M (X + lowSquare m M))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro κ _ hκ Q a j J K A h hp hfin ha hv hball hM hlaw hmass hU hcenter hg hA l V
    hmid hloss hfine
  let H := side J ^ (-(m:ℝ)-3)
  let f := fullEnv Q q l
  let F := raw Q a H f
  have hs := p.dim_lt_s
  have hH : 0 < H := zero_lt_one.trans_le (one_le_deep_height _ _)
  obtain ⟨hmaj,henv⟩ := h.majorant hs hfin hv hM hU hcenter l
  have hw : F.Weak := hcenter.weak hv hM hs hH hmaj
  have hv0 : 0 ≤ V := hC.le.trans hmid
  have hf (n : ℕ) (hn : 1 ≤ n) :
      (∫ w, F.size w n ∂F.law) ≤ V * (H * side n ^ p.kappa) := by
    have ht := side_pos n
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hw.integrable_size n)
      (ae_of_all _ fun _ ↦ bandSize_nonneg _ _)]
    exact hfine n hn
  have hsum := hw.ae_summable (C := V*H) p.kappa_pos 1 (fun n hn ↦ by
    rw [mul_assoc]; exact hf n hn)
  refine ⟨F.completeBands,hw.represents hsum,?_,?_,?_⟩
  · have hh := hcenter.loss hv hM hs hH hg hmaj
    have heq : (∫ w, F.completeBands.lost w ∂F.completeBands.law) =
        ∫ w, (Q.avg univ).toReal - (clipped Q H f w.1 univ).toReal ∂samples Q a := by
      apply integral_congr_ae
      filter_upwards [hw.ae_source_mass] with w hw'
      change (F.source w univ).toReal - _ = _
      rw [hw']
      rfl
    rw [heq]
    exact hh.trans (div_le_div_of_nonneg_right ((mul_le_mul hA henv lpNorm_nonneg
      (lpNorm_nonneg.trans hA)).trans hloss) hH.le)
  · intro n _
    have hW := recordSquare_nonneg Q q s K l (p.L*J) n
    have he := square_including_zero (n := n) (z := z) (θ := θ) hM hX.le hW hlaw hmass
      (hcenter.output_mass hv hM hs hH hmaj) (fun hn ↦
        hsing κ hκ ha hv hball hmass hn hH (measurable_fullEnv Q q l) (fullEnv_nonneg Q l)
          hW (h.cap_square hs hfin hH l n (ShearFourier.radius m q)))
    refine (middle_of_square hv hM hmass hW (add_nonneg hX.le (lowSquare_nonneg _ hM))
      hmaj.measurable (hcenter.output_finite hv hM hs hH hmaj) hw n J he).trans ?_
    have ht := side_pos n
    have hle : middleConst m M (X + lowSquare m M) ≤ V := (le_max_right _ _).trans hmid
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (middleWeight_nonneg _ _)) (by positivity)
  · intro n hn
    exact ⟨hw.integrable_size n,hf n (hp.trans hn)⟩

end FlagShear.Plan

end NullSections
