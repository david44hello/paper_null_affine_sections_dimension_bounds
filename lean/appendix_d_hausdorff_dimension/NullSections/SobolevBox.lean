-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### The iterated interval Sobolev inequality on a box -/

/-- On a nondegenerate interval the square of every value is bounded by three times
the mean square energy, with the derivative scaled by the half-length. -/
theorem sobolev_interval_sq {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    f z ^ 2 ≤ 3 / (b - a) * ((∫ t in Icc a b, f t ^ 2) +
      ((b - a) / 2) ^ 2 * ∫ t in Icc a b, g t ^ 2) := by
  let E := fun t ↦ f t ^ 2 + ((b - a) / 2) ^ 2 * g t ^ 2
  let D := fun t ↦ (b - a) * (g t * f t + f t * g t)
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hE : Continuous E := by unfold E; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hEi := hE.integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hDi := hD.norm.integrableOn_Icc (μ := volume) (a := a) (b := b)
  obtain ⟨y, hy, hym⟩ := exists_le_setAverage
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (measure_Icc_lt_top.ne) hEi
  rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul,
    ← div_eq_inv_mul, le_div_iff₀ hpos] at hym
  have hmin : f y ^ 2 * (b - a) ≤ ∫ t in Icc a b, E t := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpos.le) hym
    exact le_add_of_nonneg_right (by positivity)
  have hftc : (∫ t in y..z, D t) = (b - a) * f z ^ 2 - (b - a) * f y ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (b - a) * f t ^ 2) ?_ (hD.intervalIntegrable y z)
    intro t ht
    have h := hd t (uIcc_subset_Icc hy hz ht)
    simp only [pow_two]
    exact (h.mul h).const_mul (b - a)
  have hbound : (b - a) * f z ^ 2 - (b - a) * f y ^ 2 ≤
      2 * ∫ t in Icc a b, E t := by
    rw [← hftc, ← integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    refine (setIntegral_mono_set hDi (ae_of_all _ fun t ↦ norm_nonneg _)
      (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hz)))).trans ?_
    refine integral_mono hDi (hEi.const_mul 2) fun t ↦ ?_
    rw [Real.norm_eq_abs]
    unfold D E
    exact abs_le.mpr ⟨by linarith [sq_nonneg (f t + (b - a) / 2 * g t)],
      by linarith [sq_nonneg (f t - (b - a) / 2 * g t)]⟩
  have heq : (∫ t in Icc a b, E t) = (∫ t in Icc a b, f t ^ 2) +
      ((b - a) / 2) ^ 2 * ∫ t in Icc a b, g t ^ 2 := by
    unfold E
    have hf₂ : Continuous (fun t ↦ f t ^ 2) := by fun_prop
    have hg₂ : Continuous (fun t ↦ g t ^ 2) := by fun_prop
    rw [integral_add hf₂.integrableOn_Icc (hg₂.integrableOn_Icc.const_mul _), integral_const_mul]
  rw [← heq, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

section Box

variable {ι : Type*} [DecidableEq ι]

open Function

private abbrev boxMeasures (a b : ι → ℝ) (i : ι) : Measure ℝ :=
  volume.restrict (Icc (a i) (b i))

-- The new coordinate is integrated last, inside the existing marginal.
private lemma sobolev_marginal_step {a b z : ι → ℝ} (hz : z ∈ Icc a b)
    {s : Finset ι} {i : ι} (hi : i ∉ s) {u v : (ι → ℝ) → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) {c w : ℝ≥0∞}
    (h : ∀ y ∈ Icc a b, u y ≤ c * ((∫⁻ t, u (update y i t) ∂boxMeasures a b i) +
      w * ∫⁻ t, v (update y i t) ∂boxMeasures a b i)) :
    lmarginal (boxMeasures a b) s u z ≤ c *
      (lmarginal (boxMeasures a b) (insert i s) u z +
        w * lmarginal (boxMeasures a b) (insert i s) v z) := by
  let μ := boxMeasures a b
  let U := lmarginal μ {i} u
  let V := lmarginal μ {i} v
  have hU : Measurable (fun t : s → ℝ ↦ U (updateFinset z s t)) :=
    (hu.lmarginal μ).comp measurable_updateFinset
  have hV : Measurable (fun t : s → ℝ ↦ V (updateFinset z s t)) :=
    (hv.lmarginal μ).comp measurable_updateFinset
  have hUV : Measurable (fun t : s → ℝ ↦ U (updateFinset z s t) + w * V (updateFinset z s t)) :=
    hU.add (measurable_const.mul hV)
  have hd := Finset.disjoint_singleton_left.mpr hi
  rw [Finset.insert_eq, lmarginal_union' μ u hu hd, lmarginal_union' μ v hv hd]
  change lmarginal μ s u z ≤ c * (lmarginal μ s U z + w * lmarginal μ s V z)
  unfold lmarginal
  rw [← lintegral_const_mul w hV, ← lintegral_add_left hU,
    ← lintegral_const_mul c hUV]
  have ha : ∀ᵐ t : s → ℝ ∂Measure.pi (fun j : s ↦ μ j), ∀ j : s, t j ∈ Icc (a j) (b j) :=
    eventually_all.mpr fun j ↦ Measure.tendsto_eval_ae_ae.eventually
      (ae_restrict_mem measurableSet_Icc)
  apply lintegral_mono_ae
  filter_upwards [ha] with t ht
  have ht' : updateFinset z s t ∈ Icc a b := by
    rw [← pi_univ_Icc]
    intro j _
    by_cases hj : j ∈ s
    · simpa [updateFinset_def, hj] using ht ⟨j, hj⟩
    · simpa [updateFinset_def, hj] using
        (show z j ∈ Icc (a j) (b j) from ⟨hz.1 j, hz.2 j⟩)
  simpa only [U, V, lmarginal_singleton] using h _ ht'

-- Integrating one more coordinate pairs each old term with its new derivative.
private lemma sobolev_tensor {a b z : ι → ℝ} (hz : z ∈ Icc a b)
    {q : Finset ι → (ι → ℝ) → ℝ≥0∞} (hq : ∀ S, Measurable (q S))
    (c w : ι → ℝ≥0∞)
    (h : ∀ S i, i ∉ S → ∀ y ∈ Icc a b, q S y ≤ c i *
      ((∫⁻ t, q S (update y i t) ∂boxMeasures a b i) +
        w i * ∫⁻ t, q (insert i S) (update y i t) ∂boxMeasures a b i))
    (s : Finset ι) :
    q ∅ z ≤ (∏ j ∈ s, c j) * ∑ S ∈ s.powerset, (∏ j ∈ S, w j) *
      lmarginal (boxMeasures a b) s (q S) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm (c i), mul_assoc, Finset.sum_powerset_insert hi,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine ih.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
    intro S hS
    have hiS := Finset.notMem_mono (Finset.mem_powerset.mp hS) hi
    have hs := sobolev_marginal_step hz hi (hq S) (hq (insert i S)) (h S i hiS)
    rw [Finset.prod_insert hiS]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private lemma sobolev_interval_lintegral {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (3 / (b - a)) *
      ((∫⁻ t in Icc a b, ENNReal.ofReal (f t ^ 2)) + ENNReal.ofReal (((b - a) / 2) ^ 2) *
        ∫⁻ t in Icc a b, ENNReal.ofReal (g t ^ 2)) := by
  have h := ENNReal.ofReal_le_ofReal (sobolev_interval_sq hab hz hf hg hd)
  have heq (k : ℝ → ℝ) (hk : Continuous k) :
      ENNReal.ofReal (∫ t in Icc a b, k t ^ 2) = ∫⁻ t in Icc a b, ENNReal.ofReal (k t ^ 2) := by
    have hk₂ : Continuous (fun t ↦ k t ^ 2) := by fun_prop
    exact ofReal_integral_eq_lintegral_ofReal hk₂.integrableOn_Icc
      (ae_of_all _ fun t ↦ sq_nonneg (k t))
  have hpos := sub_pos.mpr hab
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
    (integral_nonneg fun t ↦ sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun t ↦ sq_nonneg _)), ENNReal.ofReal_mul (sq_nonneg _),
    heq f hf, heq g hg] at h

variable [Fintype ι]

/-- The mixed first derivatives on a rectangular box control every value on that box.
`F ∅` is the function itself. For `i ∉ S`, the derivative of `F S` in the `i`th coordinate
is `F (insert i S)`. Each direction therefore occurs at most once in each term.
The constant is independent of the side lengths, their ratios and the evaluation point. -/
theorem sobolev_box_sq {a b z : ι → ℝ} (hab : ∀ i, a i < b i) (hz : z ∈ Icc a b)
    (F : Finset ι → (ι → ℝ) → ℝ) (hF : ∀ S, Continuous (F S))
    (hd : ∀ S i, i ∉ S → ∀ y ∈ Icc a b,
      HasDerivAt (fun t ↦ F S (update y i t)) (F (insert i S) y) (y i)) :
    |F ∅ z| ^ 2 ≤ 3 ^ Fintype.card ι / volume.real (Icc a b) *
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ S, ((b i - a i) / 2) ^ 2) *
        ∫ y in Icc a b, |F S y| ^ 2 := by
  let q := fun S y ↦ ENNReal.ofReal (F S y ^ 2)
  let c := fun i ↦ 3 / (b i - a i)
  let w := fun i ↦ ((b i - a i) / 2) ^ 2
  have hc (i : ι) : 0 ≤ c i := div_nonneg (by norm_num) (sub_nonneg.mpr (hab i).le)
  have hw (i : ι) : 0 ≤ w i := sq_nonneg _
  have hF₂ (S : Finset ι) : Continuous (fun y ↦ F S y ^ 2) := by fun_prop
  have hq (S : Finset ι) : Measurable (q S) := (hF₂ S).measurable.ennreal_ofReal
  have h := sobolev_tensor hz hq (fun i ↦ ENNReal.ofReal (c i))
    (fun i ↦ ENNReal.ofReal (w i)) (by
      intro S i hi y hy
      have hu : Continuous (fun t ↦ update y i t) := continuous_const.update i continuous_id
      have hs := sobolev_interval_lintegral (hab i)
        (show y i ∈ Icc (a i) (b i) from ⟨hy.1 i, hy.2 i⟩)
        ((hF S).comp hu) ((hF (insert i S)).comp hu) (by
          intro t ht
          have hyt : update y i t ∈ Icc a b := by
            rw [← pi_univ_Icc]
            intro j _
            by_cases hj : j = i
            · subst j; simpa using ht
            · simpa [hj] using (show y j ∈ Icc (a j) (b j) from ⟨hy.1 j, hy.2 j⟩)
          simpa only [comp_def, update_self, update_idem] using hd S i hi _ hyt)
      simpa only [comp_apply, update_eq_self] using hs) Finset.univ
  have hμ : Measure.pi (boxMeasures a b) = volume.restrict (Icc a b) := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  simp only [lmarginal_univ, hμ] at h
  have hcprod : 3 ^ Fintype.card ι / volume.real (Icc a b) = ∏ i, c i := by
    simp only [c, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      measureReal_def, Real.volume_Icc_pi_toReal (show a ≤ b from fun i ↦ (hab i).le)]
  have hsum (S : Finset ι) : 0 ≤ (∏ i ∈ S, w i) * ∫ y in Icc a b, F S y ^ 2 :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hw i) (integral_nonneg fun _ ↦ sq_nonneg _)
  simp only [sq_abs, hcprod]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hc i)
      (Finset.sum_nonneg fun S _ ↦ hsum S)),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hc i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hc i),
    ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ hsum S)]
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hw i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hw i),
    ofReal_integral_eq_lintegral_ofReal (hF₂ S).integrableOn_Icc
      (ae_of_all _ fun y ↦ sq_nonneg (F S y))]

/-- Supremum form of `sobolev_box_sq`, including the boundary of the box. -/
theorem sobolev_box_sup_sq {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (F : Finset ι → (ι → ℝ) → ℝ) (hF : ∀ S, Continuous (F S))
    (hd : ∀ S i, i ∉ S → ∀ y ∈ Icc a b,
      HasDerivAt (fun t ↦ F S (update y i t)) (F (insert i S) y) (y i)) :
    (⨆ z : Icc a b, |F ∅ z| ^ 2) ≤ 3 ^ Fintype.card ι / volume.real (Icc a b) *
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ S, ((b i - a i) / 2) ^ 2) *
        ∫ y in Icc a b, |F S y| ^ 2 := by
  have : Nonempty (Icc a b) := ⟨a, le_rfl, fun i ↦ (hab i).le⟩
  exact ciSup_le fun z ↦ sobolev_box_sq hab z.property F hF hd

/-- Center and radius version, with the exact product of squared radii. -/
theorem sobolev_box_center_sq (x : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (F : Finset ι → (ι → ℝ) → ℝ) (hF : ∀ S, Continuous (F S))
    (hd : ∀ S i, i ∉ S → ∀ y ∈ Icc (x - r) (x + r),
      HasDerivAt (fun t ↦ F S (update y i t)) (F (insert i S) y) (y i)) :
    |F ∅ x| ^ 2 ≤ 3 ^ Fintype.card ι / volume.real (Icc (x - r) (x + r)) *
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (∏ i ∈ S, r i ^ 2) *
        ∫ y in Icc (x - r) (x + r), |F S y| ^ 2 := by
  have hab (i : ι) : (x - r) i < (x + r) i :=
    (sub_lt_self _ (hr i)).trans (lt_add_of_pos_right _ (hr i))
  have hx : x ∈ Icc (x - r) (x + r) :=
    ⟨fun i ↦ sub_le_self _ (hr i).le, fun i ↦ le_add_of_nonneg_right (hr i).le⟩
  have hlen (i : ι) : ((x + r) i - (x - r) i) / 2 = r i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simpa only [hlen] using sobolev_box_sq hab hx F hF hd

/-- On the unit parameter cube the side scales can be absorbed into the directions.
This also works when the directions are linearly dependent. The integral uses
Lebesgue measure in the parameters, so the cube volume is `2 ^ Fintype.card ι`. -/
theorem sobolev_box_directional_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (v : ι → X) (F : Finset ι → X → ℝ) (hF : ∀ S, Continuous (F S))
    (hd : ∀ S i, i ∉ S → ∀ y : X,
      HasDerivAt (fun t : ℝ ↦ F S (y + t • v i)) (F (insert i S) y) 0)
    {z : ι → ℝ} (hz : z ∈ Icc (-1) 1) :
    |F ∅ (x + ∑ i, z i • v i)| ^ 2 ≤ (3 / 2 : ℝ) ^ Fintype.card ι *
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        ∫ y in Icc (-1 : ι → ℝ) 1, |F S (x + ∑ i, y i • v i)| ^ 2 := by
  let p := fun y : ι → ℝ ↦ x + ∑ i, y i • v i
  have hp : Continuous p := by unfold p; fun_prop
  have hup (y : ι → ℝ) (i : ι) (t : ℝ) : p (update y i t) = p y + (t - y i) • v i := by
    have hsum : (∑ j ∈ Finset.univ.erase i, update y i t j • v j) =
        ∑ j ∈ Finset.univ.erase i, y j • v j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [update_of_ne (Finset.mem_erase.mp hj).1]
    unfold p
    rw [← Finset.add_sum_erase _ (fun j ↦ update y i t j • v j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ y j • v j) (Finset.mem_univ i), hsum,
      update_self, sub_smul]
    abel
  have hab (i : ι) : (-1 : ι → ℝ) i < (1 : ι → ℝ) i := by norm_num
  have h := sobolev_box_sq hab hz (fun S ↦ F S ∘ p) (fun S ↦ (hF S).comp hp) (by
    intro S i hi y _
    simp only [comp_apply, hup]
    apply HasDerivAt.comp_sub_const (f := fun t : ℝ ↦ F S (p y + t • v i)) (y i) (y i)
    rw [sub_self]
    exact hd S i hi (p y))
  have hv : volume.real (Icc (-1 : ι → ℝ) 1) = 2 ^ Fintype.card ι := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (show (-1 : ι → ℝ) ≤ 1 from
      fun i ↦ (hab i).le)]
    norm_num
  have hr (i : ι) : ((1 : ι → ℝ) i - (-1 : ι → ℝ) i) / 2 = 1 := by norm_num
  simpa only [hv, hr, one_pow, Finset.prod_const_one, one_mul, div_pow, comp_apply, p] using h

end Box

end NullSections
