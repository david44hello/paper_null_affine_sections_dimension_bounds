-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.SphereCap
public import NullSections.HyperMeasure

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k : ℕ}

/-- Tuples of frames from W whose normals are linearly independent with a lower bound. -/
private def tfSet (hk : 1 ≤ k) (W : Set (Ortho k)) (γ : ℝ) (r : ℕ) : Set (Fin r → Ortho k) :=
  {V | (∀ i, V i ∈ W) ∧ ∀ a : Fin r → ℝ, γ^r*‖a‖ ≤ ‖∑ i, a i • normal hk (V i)‖}

private lemma tfSet_measurable (hk : 1 ≤ k) {W : Set (Ortho k)} (hW : MeasurableSet W) (γ : ℝ)
    (r : ℕ) : MeasurableSet (tfSet hk W γ r) := by
  have hO : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  have h1 : MeasurableSet {V : Fin r → Ortho k | ∀ i, V i ∈ W} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hW
  have h2 : IsClosed {V : Fin r → Ortho k | ∀ a : Fin r → ℝ,
      γ^r*‖a‖ ≤ ‖∑ i, a i • normal hk (V i)‖} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun a => isClosed_le continuous_const (Continuous.norm ?_)
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_normal hk).comp (continuous_apply i)).const_smul (a i)
  exact h1.inter h2.measurableSet

/-- A vector orthogonal to fewer than k given vectors. -/
private lemma tf_orthogonal {r : ℕ} (hr : r < k) (w : Fin r → E k) :
    ∃ v : E k, v ≠ 0 ∧ ∀ i, inner ℝ (w i) v = 0 := by
  let S := Submodule.span ℝ (range w)
  have h1 : Module.finrank ℝ S ≤ r := by
    have h : Module.finrank ℝ S ≤ Fintype.card (Fin r) := finrank_range_le_card (R := ℝ) w
    rwa [Fintype.card_fin] at h
  have h2 := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : Sᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h3
  exact ⟨v, hv0, fun i => (Submodule.mem_orthogonal S v).mp hv _
    (Submodule.subset_span (mem_range_self i))⟩

/-- One more independent normal. -/
private lemma tf_step (hk : 1 ≤ k) {W : Set (Ortho k)} {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) {r : ℕ} (V : Fin (r+1) → Ortho k)
    (hV : (fun i => V i.succ) ∈ tfSet hk W (c*t/2) r) (h0 : V 0 ∈ W) {v : E k} (hv : v ≠ 0)
    (hvo : ∀ i, inner ℝ (normal hk (V (Fin.succ i))) v = 0)
    (hs : c*t*‖v‖ ≤ |inner ℝ (normal hk (V 0)) v|) : V ∈ tfSet hk W (c*t/2) (r+1) := by
  have hct : 0 < c*t := mul_pos hc ht
  have hct1 : c*t ≤ 1 := mul_le_one₀ hc1 ht.le ht1
  set γ := c*t/2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγr : 0 < γ^r := by positivity
  have hγr1 : γ^r ≤ 1 := pow_le_one₀ hγ0.le (by linarith)
  refine ⟨fun i => Fin.cases h0 (fun i => hV.1 i) i, fun a => ?_⟩
  set u := ∑ i, a i • normal hk (V i) with hu
  have hsum : u = a 0 • normal hk (V 0) + ∑ i : Fin r, a i.succ • normal hk (V i.succ) := by
    rw [hu, Fin.sum_univ_succ]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner : inner ℝ u v = a 0 * inner ℝ (normal hk (V 0)) v := by
    rw [hsum, inner_add_left, sum_inner, real_inner_smul_left]
    simp [real_inner_smul_left, hvo]
  have hb : |a 0| * (2*γ) ≤ ‖u‖ := by
    have h1 : |a 0| * (c*t*‖v‖) ≤ ‖u‖*‖v‖ := by
      refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
      rw [← abs_mul, ← hinner]
      exact abs_real_inner_le_norm _ _
    rw [← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 hvn
    rw [hγ]
    linarith
  have hrest : γ^r*‖fun i : Fin r => a i.succ‖ ≤ ‖u‖+|a 0| := by
    refine (hV.2 fun i => a i.succ).trans ?_
    have h1 : ∑ i : Fin r, a i.succ • normal hk (V i.succ) = u - a 0 • normal hk (V 0) := by
      rw [hsum]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_normal, mul_one, Real.norm_eq_abs]
  have hall : ‖a‖ ≤ ‖u‖/γ^(r+1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [le_div_iff₀ (by positivity), pow_succ, Real.norm_eq_abs]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : |a 0| * (γ^r*γ) ≤ |a 0| * (1*γ) := by gcongr
      have h2 : 0 ≤ |a 0| * γ := by positivity
      linarith
    · have h1 : |a i.succ| ≤ ‖fun i : Fin r => a i.succ‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (fun i : Fin r => a i.succ) i
      have h2 : |a i.succ| * (γ^r*γ) ≤ (γ^r*‖fun i : Fin r => a i.succ‖)*γ := by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ γ^r*γ by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_right hrest hγ0.le
      have h4 : ‖u‖*γ ≤ ‖u‖*(1/2) := by gcongr; linarith
      linarith
  rwa [le_div_iff₀ (by positivity), mul_comm] at hall

/-- Draw k independent uniform frames. With probability at least (t/2)^k they all lie in a given
set of probability at least t, and every vector has a component of at least c t^k times its norm
along one of the k normals. -/
theorem transverse_frames (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℝ) (W : Set (Ortho k)), 0 < t → t ≤ 1 → MeasurableSet W →
      ENNReal.ofReal t ≤ frameLaw k W →
      ENNReal.ofReal ((t/2)^k) ≤ Measure.pi (fun _ : Fin k => frameLaw k)
        {V | (∀ i, V i ∈ W) ∧ ∀ h : E k, ∃ i, c*t^k*‖h‖ ≤ |inner ℝ (normal hk (V i)) h|} := by
  obtain ⟨K, hK, hcap⟩ := sphere_cap k 1 le_rfl hk
  let c := min 1 (1/(2*K))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcK : K*c ≤ 1/2 := by
    have h1 : c ≤ 1/(2*K) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    have h3 : K*(1/(2*K)) = 1/2 := by field_simp
    linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨(c/2)^k/k, by positivity, fun t W ht ht1 hW hWt => ?_⟩
  -- one good draw for each earlier tuple
  have one (v : E k) (hv : v ≠ 0) : ENNReal.ofReal (t/2) ≤
      frameLaw k {x | x ∈ W ∧ c*t*‖v‖ ≤ |inner ℝ (normal hk x) v|} := by
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hs := hcap v (c*t*‖v‖) hv (by positivity)
    have h1 : K*((c*t*‖v‖)/‖v‖)^1 ≤ t/2 := by
      rw [pow_one, mul_div_cancel_right₀ _ hvn.ne']
      have := mul_le_mul_of_nonneg_right hcK ht.le
      linarith
    have h2 : frameLaw k W ≤ frameLaw k {x | x ∈ W ∧ c*t*‖v‖ ≤ |inner ℝ (normal hk x) v|} +
        ENNReal.ofReal (t/2) := by
      refine le_trans ?_ (add_le_add le_rfl (hs.trans (ENNReal.ofReal_le_ofReal h1)))
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      rcases le_total (c*t*‖v‖) |inner ℝ (normal hk x) v| with h | h
      · exact Or.inl ⟨hx, h⟩
      · refine Or.inr ?_
        change ‖coords hk x v‖ ≤ _
        rwa [coords_one]
    have h3 : ENNReal.ofReal t = ENNReal.ofReal (t/2) + ENNReal.ofReal (t/2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    have h4 := hWt.trans h2
    rw [h3] at h4
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4
  have all (r : ℕ) (hr : r ≤ k) : ENNReal.ofReal ((t/2)^r) ≤
      Measure.pi (fun _ : Fin r => frameLaw k) (tfSet hk W (c*t/2) r) := by
    induction r with
    | zero =>
      have h : tfSet hk W (c*t/2) 0 = univ := by
        refine eq_univ_of_forall fun V => ⟨fun i => i.elim0, fun a => ?_⟩
        have : a = 0 := Subsingleton.elim _ _
        simp [this]
      rw [h, measure_univ, pow_zero, ENNReal.ofReal_one]
    | succ r ih =>
      have ih' := ih (by omega)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Ortho k) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => frameLaw k) 0
      have hG := tfSet_measurable hk hW (c*t/2) (r+1)
      have hpre : tfSet hk W (c*t/2) (r+1) = e ⁻¹' (e.symm ⁻¹' tfSet hk W (c*t/2) (r+1)) := by
        rw [← preimage_comp]
        simp
      rw [hpre, hmp.measure_preimage_equiv,
        Measure.prod_apply_symm (e.symm.measurable hG)]
      have hT := tfSet_measurable hk hW (c*t/2) r
      calc ENNReal.ofReal ((t/2)^(r+1))
          = ENNReal.ofReal (t/2) * ENNReal.ofReal ((t/2)^r) := by
            rw [← ENNReal.ofReal_mul (by linarith), pow_succ, mul_comm]
        _ ≤ ENNReal.ofReal (t/2) *
            Measure.pi (fun _ : Fin r => frameLaw k) (tfSet hk W (c*t/2) r) := by gcongr
        _ = ∫⁻ _V in tfSet hk W (c*t/2) r, ENNReal.ofReal (t/2)
              ∂Measure.pi (fun _ : Fin r => frameLaw k) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ V in tfSet hk W (c*t/2) r, frameLaw k ((fun x => (x, V)) ⁻¹'
              (e.symm ⁻¹' tfSet hk W (c*t/2) (r+1)))
              ∂Measure.pi (fun _ : Fin r => frameLaw k) := by
            refine setLIntegral_mono' hT fun V hV => ?_
            obtain ⟨v, hv, hvo⟩ := tf_orthogonal (by omega : r < k) fun i => normal hk (V i)
            refine (one v hv).trans (measure_mono fun x hx => ?_)
            change e.symm (x, V) ∈ tfSet hk W (c*t/2) (r+1)
            have h0 : e.symm (x, V) 0 = x := by simp [e, MeasurableEquiv.piFinSuccAbove]
            have h1 (i : Fin r) : e.symm (x, V) i.succ = V i := by
              simp [e, MeasurableEquiv.piFinSuccAbove]
            refine tf_step hk hc hc1 ht ht1 _ ?_ (by rw [h0]; exact hx.1) hv
              (fun i => by rw [h1]; exact hvo i) (by rw [h0]; exact hx.2)
            simpa only [h1] using hV
        _ ≤ _ := setLIntegral_le_lintegral _ _
  refine (all k le_rfl).trans (measure_mono fun V hV => ⟨hV.1, fun h => ?_⟩)
  -- the normals span, and the coefficients of h are bounded
  have hγ : 0 < (c*t/2)^k := by positivity
  let L : (Fin k → ℝ) →ₗ[ℝ] E k := Fintype.linearCombination ℝ fun i => normal hk (V i)
  have hL (a : Fin k → ℝ) : L a = ∑ i, a i • normal hk (V i) := Fintype.linearCombination_apply ..
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun a ha => ?_
    have h1 := hV.2 a
    rw [← hL, ha, norm_zero] at h1
    have : ‖a‖ ≤ 0 := by
      by_contra hn
      have := mul_pos hγ (not_le.mp hn)
      linarith
    exact norm_le_zero_iff.mp this
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  obtain ⟨a, ha⟩ := hsurj h
  by_contra! hno
  have hne : 0 < ‖h‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have := hno ⟨0, hk⟩
    rw [h0] at this
    simp at this
  have h1 : ‖h‖^2 = ∑ i, a i * inner ℝ (normal hk (V i)) h := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [← ha]
    rw [hL, sum_inner]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have h2 : ‖h‖^2 < ∑ _i : Fin k, ‖a‖*((c/2)^k/k*t^k*‖h‖) + 0 ∨ ‖a‖ = 0 := by
    by_cases h0 : ‖a‖ = 0
    · exact Or.inr h0
    · left
      have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      rw [h1, add_zero]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      refine (le_abs_self _).trans_lt ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (abs_nonneg _)).trans_lt ?_
      exact mul_lt_mul_of_pos_left (hno i) hapos
  have h3 := hV.2 a
  rw [← hL, ha] at h3
  have h4 : (c*t/2)^k = (c/2)^k*t^k := by rw [← mul_pow]; ring_nf
  rcases h2 with h2 | h2
  · rw [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h5 : (k:ℝ)*(‖a‖*((c/2)^k/k*t^k*‖h‖)) = ((c*t/2)^k*‖a‖)*‖h‖ := by
      rw [h4]; field_simp
    rw [h5] at h2
    have := mul_le_mul_of_nonneg_right h3 hne.le
    nlinarith
  · have : a = 0 := norm_eq_zero.mp h2
    rw [this, map_zero] at ha
    rw [← ha, norm_zero] at hne
    exact lt_irrefl _ hne

end NullSections
