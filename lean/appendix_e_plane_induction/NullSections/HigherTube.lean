-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.TubeUpper
public import NullSections.CapLower
public import NullSections.TraceEnergy
public import NullSections.Exhaust
public import NullSections.PairingGap
public import NullSections.Spatial
public import NullSections.CountOutput
public import NullSections.TailGain
public import NullSections.Dimension
public import NullSections.Derivative
public import NullSections.Cells
public import NullSections.Pairing
public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ} {d g h p : ℝ} {P : Chart k m}

/-- The decay estimate used in Section 5, for one fixed chart with matrix volume and the same ball
exponents at all sides: m + g for the average and m - h for the outputs, with 0 ≤ h < g. If the
mollified pairing decays like some positive power of the side, as DeepEstimate says, then it
decays like every power below (g-h)/2. Proved from CutoffPrinted in CutoffPrinted.lean, theorem
cutoff_input. -/
def CutoffInput : Prop :=
  ∀ (b m : ℕ) (R : Chart b m) (g h B M : ℝ), 1 ≤ m → 1 ≤ b → 0 < B → 0 < M → 0 ≤ h → IsCompact R.K →
    R.ξ = matrixLaw b m B → (∀ᵐ A ∂R.ξ, R.σ A R.Kᶜ = 0) →
    (∀ᵐ A ∂R.ξ, R.σ A univ ≤ ENNReal.ofReal M) →
    AllScaleBallBound R.avg ((m:ℝ)+g) M →
    (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) ((m:ℝ)-h) M) → h < g → DeepEstimate R →
    ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) → ∀ β : ℝ, β < (g-h)/2 →
      ∀ᶠ n in atTop, pairing R ψ n ≤ ENNReal.ofReal (side n ^ β)

/-- Samples whose charge is too large have a summable mass. -/
private lemma ht_charge_tail (R : Chart b m) {B : ℝ} (hbox : R.ξ (matBox b m B)ᶜ = 0) (hB : 0 < B)
    (S : Set (Sample b m)) (hS : MeasurableSet S) {β e : ℝ} (he : 0 < e)
    (hpair : ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) →
      ∀ᶠ n in atTop, pairing (R.cut S hS) ψ n ≤ ENNReal.ofReal (side n ^ β)) :
    ∀ᵐ x ∂(R.cut S hS).joint, ∀ᶠ n in atTop,
      charge R (R.cut S hS) n x < ENNReal.ofReal (side n ^ ((m:ℝ)+β-e)) := by
  obtain ⟨ψ, C, hψ, heven, hC, hcharge⟩ := Chart.charge_bound (k := b) (m := m) hB
  let Q := R.cut S hS
  have htail : ∀ᶠ n in atTop, Q.joint {x | ENNReal.ofReal (side n ^ ((m:ℝ)+β-e)) ≤ charge R Q n x} ≤
      ENNReal.ofReal (side n ^ e) * ENNReal.ofReal C := by
    filter_upwards [hpair ψ hψ heven] with n hn
    have hr := side_pos n
    have ht : 0 < side n ^ ((m:ℝ)+β-e) := Real.rpow_pos_of_pos hr _
    have hmeas : Measurable (charge R Q n) := measurable_cell_charge n Q.avg Q.σ R.σ
    refine (meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_of_le_mul ?_)
    refine (hcharge R hbox S hS n).trans ((mul_le_mul' le_rfl hn).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : side n ^ e * side n ^ ((m:ℝ)+β-e) = side n ^ m * side n ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    calc
      C * side n ^ m * side n ^ β = C * (side n ^ m * side n ^ β) := mul_assoc _ _ _
      _ = side n ^ e * C * side n ^ ((m:ℝ)+β-e) := by rw [← h1]; ring
  filter_upwards [ae_avoid_power_tail he ENNReal.ofReal_ne_top htail] with x hx
  filter_upwards [hx] with n hn using not_le.mp hn

/-- One starting level: the cutoff bound on the cut gives a lower bound for the
original individual cells. -/
private lemma ht_at_start (cutoff : CutoffInput) (source : FlagSource) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hh : 0 ≤ h) {p g β e : ℝ} (hp : 0 < p) (hg : max (j:ℝ) h < g)
    (hβ : β < (g-h)/2) (he : 0 < e) (R : Chart b m) (hR : SliceLaw R j h) (N : ℕ) :
    ∀ᵐ x ∂R.joint, x ∈ startSet R p g N → ∀ᶠ n in atTop,
      side n ^ ((m:ℝ)+b-β+3*e) ≤ R.f n x := by
  obtain ⟨B, M, hB, hM, hv, hξ, ho⟩ := hR
  have hhg : h < g := (le_max_right (j:ℝ) h).trans_lt hg
  let S := startSet R p g N
  have hS : MeasurableSet S := measurableSet_startSet R p g N
  let Q := R.cut S hS
  obtain ⟨M', hMM, hc, ha⟩ := startSet_cut hv hB hM hp (hh.trans_lt hhg) N
  have hvQ : Q.Valid j ((m:ℝ)+p) B M' := hc.valid 0 Q rfl
  have hout : ∀ᵐ A ∂Q.ξ, AllScaleBallBound (Q.out A) ((m:ℝ)-h) M' := by
    change ∀ᵐ A ∂R.ξ, _
    filter_upwards [ho] with A hA
    apply AllScaleBallBound.of_le (pushPAKernel_restrictSpatialKernel_le R.σ S hS A)
    intro t ht ht1 x
    exact (hA t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg ht.le _)))
  have deep : DeepEstimate Q :=
    fixed_source_of_flags source energy_modulus hm hj hh Q p g B M' hp hg hB hc hξ ha hout
  have hcharge := ht_charge_tail R hv.chart hB S hS (β := β) he fun ψ hψ heven =>
    cutoff b m Q g h B M' hm hb hB hc.pos hh hvQ.compact hξ hvQ.onK hvQ.bounded ha hout hhg deep
      ψ hψ heven β hβ
  obtain ⟨T, hT, hrad⟩ := hvQ.output_radius hB.le
  have hcount : ∀ᵐ x ∂Q.joint, ∀ z : ℝ, (m:ℝ) < z → ∀ᶠ n in atTop,
      side n ^ z ≤ Q.pOut n x := ae_outputCube_mass_lower Q.ξ Q.σ hT hrad
  have hjoint : Q.joint = R.joint.restrict S :=
    jointSpatialMeasure_restrictSpatialKernel R.ξ R.σ S hS
  have hpos : ∀ᵐ x ∂Q.joint, ∀ n, 0 < R.f n x := by
    rw [hjoint]
    exact ae_restrict_of_ae R.f_pos_ae_all
  have hmain : ∀ᵐ x ∂Q.joint, ∀ᶠ n in atTop, side n ^ ((m:ℝ)+b-β+3*e) ≤ R.f n x := by
    filter_upwards [hcharge, hcount, spatial_counts Q, hpos] with x hx1 hx2 hx3 hx4
    filter_upwards [hx1, hx2 (m+e) (by linarith), hx3.2 e he, eventually_gt_atTop 0]
      with n hn1 hn2 hn3 hn0
    have hr := side_pos n
    have hq : side n ^ ((m:ℝ)+b+e) ≤ Q.q n x := by
      refine (rate_le_iff hn0 (hx3.1 n)).mp ?_
      linarith
    have hfin : R.σ x.1 (spatialCube n (spatialCell n x.2)) ≠ ∞ := measure_ne_top _ _
    have hne : R.σ x.1 (spatialCube n (spatialCell n x.2)) ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp (hx4 n)).1.ne'
    have hprod : Q.q n x * Q.pOut n x ≤ side n ^ ((m:ℝ)+β-e) * R.f n x := by
      have h1 := (ENNReal.div_le_iff hne hfin).mp hn1.le
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)] at h2
    have h3 := (mul_le_mul hq hn2 (Real.rpow_nonneg hr.le _) (hx3.1 n).le).trans hprod
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hr.le (-((m:ℝ)+β-e)))
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← mul_assoc, ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, one_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 1
    ring
  rwa [hjoint, ae_restrict_iff' hS] at hmain

/-- The comparison on one conditional quotient chart, by exhaustion with ball bounds
on the average and the individual measures. -/
theorem chart_average (cutoff : CutoffInput) (source : FlagSource) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hb : 1 ≤ b) (hh : 0 ≤ h) (hp : 0 < p) (hg : max (j:ℝ) h < g) (R : Chart b m)
    (hR : SliceLaw R j h) :
    ∀ᵐ x ∂R.joint, Lower (massRate (chartMasses R x).1) ((m:ℝ)+g) →
      Lower (massRate (chartMasses R x).2.1) ((m:ℝ)+p) →
      Upper (massRate (chartMasses R x).2.1) ((m:ℝ)+b-(g-h)/2) := by
  have hall : ∀ᵐ x ∂R.joint, ∀ p' g' β e : ℚ, ∀ N : ℕ, 0 < (p':ℝ) → max (j:ℝ) h < g' →
      (β:ℝ) < (g'-h)/2 → 0 < (e:ℝ) → x ∈ startSet R p' g' N → ∀ᶠ n in atTop,
      side n ^ ((m:ℝ)+b-β+3*e) ≤ R.f n x := by
    refine ae_all_iff.mpr fun p' => ae_all_iff.mpr fun g' => ae_all_iff.mpr fun β =>
      ae_all_iff.mpr fun e => ae_all_iff.mpr fun N => ?_
    by_cases hc : 0 < (p':ℝ) ∧ max (j:ℝ) h < g' ∧ (β:ℝ) < (g'-h)/2 ∧ 0 < (e:ℝ)
    · filter_upwards [ht_at_start cutoff source hm hj hb hh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 R hR N]
        with x hx _ _ _ _ using hx
    · exact ae_of_all _ fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc
  filter_upwards [hall, R.f_pos_ae_all, R.q_pos_ae_all] with x hx hf hq hlowq hlowf
  intro ε hε
  obtain ⟨p', hp1, hp2⟩ := exists_rat_btwn hp
  obtain ⟨g', hg1, hg2⟩ := exists_rat_btwn (max_lt hg (show g-ε/2 < g by linarith))
  obtain ⟨hg3, hg4⟩ := max_lt_iff.mp hg1
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show (g'-h)/2-ε/4 < (g'-h)/2 by linarith)
  obtain ⟨e, he1, he2⟩ := exists_rat_btwn (show (0:ℝ) < ε/6 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlowq (g-g') (by linarith)).and
    ((hlowf (p-p') (by linarith)).and (eventually_gt_atTop 0)))
  have hmem : x ∈ startSet R p' g' N := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hN n hn
    change (m:ℝ)+g-(g-g') ≤ rate n (R.q n x) at h1
    change (m:ℝ)+p-(p-p') ≤ rate n (R.f n x) at h2
    exact ⟨(le_rate_iff h3 (hq n)).mp (by linarith), (le_rate_iff h3 (hf n)).mp (by linarith)⟩
  filter_upwards [hx p' g' β e N hp1 hg3 hβ2 he1 hmem, eventually_gt_atTop 0] with n hn hn0
  have h1 : rate n (R.f n x) ≤ (m:ℝ)+b-β+3*e := (rate_le_iff hn0 (hf n)).mpr hn
  change rate n (R.f n x) - ε ≤ _
  linarith

/-- Section 5, comparison on the quotient. If the average over the free columns has lower exponent
m + g, with g above j and above k - 2d, then the tube estimate (2.1) holds with H = m + b - (g -
(k-2d))/2. -/
theorem tube_of_average (cutoff : CutoffInput) (source : FlagSource) (setup : Setup P j d)
    (hb : 3 ≤ b) (hbk : b < k) (hp : 0 < ind k b d) (hg : max (j:ℝ) (loss k d) < g)
    (hq : ∀ᵐ ω ∂draws P, Lower (qRate P ω b) ((m:ℝ)+g)) :
    Tube P hbk.le ((m:ℝ)+b-(g-loss k d)/2) := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast setup.2.2.1
  exact tube_of_upper hbk (upper_of_slices setup (by omega) hbk _ _ _
    (fun R hR => chart_average cutoff source setup.1 setup.2.2.1 (by omega)
      (by unfold loss; linarith [setup.2.2.2.2.1]) hp hg R hR) hq
    (cap_lower setup.1 (by linarith [setup.2.2.2.1]) setup.2.2.2.2.2 (by omega) hbk.le))

end NullSections
