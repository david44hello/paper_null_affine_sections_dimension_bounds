-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Core

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Invariant charts with only the zeroth Gaussian estimate

Above s = m + 2 the return argument still gives a gain of two over the
unsigned product exponent. A positive chart then needs dimension at least s + 2.
-/

variable {k m j : ℕ} {s B M C : ℝ} {P : Chart k m}

theorem GaussianDifferences.weaken {R : ClassOf k m} {θ θ' : ℝ}
    (h : GaussianDifferences R θ) (ht : θ ≤ θ') : GaussianDifferences R θ' := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro n P hp S hS i X Y Q hX hY hx hy
  refine (h n P hp S hS i X Y hX hY hx hy).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (side_pos i)
      (side_le_one i) (by linarith)) hK.le) (Real.sqrt_nonneg _))) _

/-- Only record exponents at or above the unsigned threshold are needed. -/
def MatrixZero (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    ∀ z : ℝ, s+m ≤ z → DeepZero (largeProblems k m j s B M C) z

/-- Restart the capped iteration at s + m. At exponent x use the extra
margin x−2(m+a) to weaken the Gaussian bound without weakening the record. -/
theorem MatrixZero.product_tail (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+2 < s) (hB : 0 < B) (hM : 0 < M) (hC : 1 ≤ C) :
    ProductTail (largeProblems k m j s B M C) (s+m+2) := by
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  obtain ⟨_,hc⟩ := large_common k m j s B M C (by linarith) hM
  have hbase := initial_product_tail hk hm j (by linarith : (m:ℝ) < s) C hB hM
  refine unsigned_iteration (θ := 2*(m:ℝ)) (by norm_num) (by linarith) hbase ?_
  intro x hx _ ht
  let a := min 2 ((x-2*m)/2)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  have ha' : a ≤ 2 := min_le_left _ _
  let z := 2*((m:ℝ)+a)
  have hzx : z ≤ x := by
    unfold z
    linarith [show a ≤ (x-2*m)/2 from min_le_right _ _]
  have hz : (x-(x-z))/2-m = a := by unfold z; ring
  have hg := (h B M C hB hM hC x hx).gain (hz.le.trans ha')
  have hd := (matrix_differences hk hm hB j s M C).weaken (sub_nonneg.mpr hzx)
  have hp := pairing_of_endpoints hc hd
    (ha.trans_eq hz.symm) (hg.endpoints (large_floor _ _ _ _ _ _ hC))
  have hr := hp.ratio hc hB (by linarith) ht
  exact (hc.from_ratio hr).mono (by change s+m+a ≤ _; linarith)

/-- The gain of two holds on any fixed matrix-volume chart. -/
theorem MatrixZero.fixed (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+2 < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B) :
    P.Exponent (s+m+2) := by
  rcases eq_or_ne P.mass 0 with h0 | hpos
  · have hz : P.joint = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [Chart.Exponent, hz]
  exact (h.product_tail hk hm hs hB hM le_rfl).exponent
    (hv.eventually_large hξ (bot_lt_iff_ne_bot.mpr hpos))

open ProbabilityTheory in
/-- Move the density into the individual measures. In particular the compact
support and joint law of a selected chart are both preserved. -/
theorem Chart.Valid.exists_matrixLaw (hv : P.Valid j s B M) (hM : 0 < M)
    (hd : BoundedDensity P B) :
    ∃ (Q : Chart k m) (N : ℝ), 0 < N ∧ Q.Valid j s B N ∧
      Q.ξ = matrixLaw k m B ∧ Q.K = P.K ∧ Q.joint = P.joint := by
  obtain ⟨c, hc, w, hw, hbound, _, hξ⟩ := hd.exists_weight
  let σ : Kernel (Mat k m) (Z k m) :=
    ⟨fun A ↦ w A • P.σ A, Measure.measurable_of_measurable_coe _ fun _ hS ↦
      hw.mul (P.σ.measurable_coe hS)⟩
  have hσ : IsFiniteKernel σ := by
    obtain ⟨D, hD, hD'⟩ := P.finiteKernel.exists_univ_le
    exact ⟨ENNReal.ofReal c * D, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD,
      fun A ↦ mul_le_mul' (hbound A) (hD' A)⟩
  let Q : Chart k m := ⟨P.K, matrixLaw k m B, σ, matrixLaw_isFinite k m B, hσ⟩
  have he : Q.joint = P.joint := by
    ext S hS
    rw [Chart.joint, Chart.joint, jointSpatialMeasure_apply _ _ hS,
      jointSpatialMeasure_apply _ _ hS, ← hξ, lintegral_withDensity_eq_lintegral_mul _ hw
        (Kernel.measurable_kernel_prodMk_left (κ := P.σ) hS)]
    rfl
  have transfer {F : Mat k m → Prop} (hf : ∀ᵐ A ∂P.ξ, F A) :
      ∀ᵐ A ∂matrixLaw k m B, w A ≠ 0 → F A := by
    rwa [← ae_withDensity_iff hw, hξ]
  have bound (A : Mat k m) (S : Set (Z k m)) (t : ℝ)
      (ht : w A ≠ 0 → P.σ A S ≤ ENNReal.ofReal t) :
      Q.σ A S ≤ ENNReal.ofReal (c*t) := by
    change w A * P.σ A S ≤ _
    rw [ENNReal.ofReal_mul hc.le]
    by_cases hA : w A = 0
    · simp [hA]
    exact mul_le_mul' (hbound A) (ht hA)
  refine ⟨Q, c*M, mul_pos hc hM, ?_, rfl, rfl, he⟩
  refine ⟨hv.compact, matrixLaw_compl_matBox k m B, ?_, ?_, ?_, ?_⟩
  · filter_upwards [transfer hv.onK] with A hA
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr hA)
  · filter_upwards [transfer hv.bounded] with A hA using bound A univ M hA
  · filter_upwards [transfer hv.growth] with A hA r hr hr' x
    rw [mul_assoc]
    exact bound A _ _ fun hn ↦ hA hn r hr hr' x
  · rw [he]
    exact hv.zero

/-- Above the cap, a nonzero bounded-density chart forces dimension at least s + 2. -/
theorem MatrixZero.dimension (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+2 < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) (hp : 0 < P.mass) :
    ENNReal.ofReal (s+2) ≤ dimH P.K := by
  obtain ⟨Q,N,hN,hQ,hξ,hK,he⟩ := hv.exists_matrixLaw hM hd
  have hmass : 0 < Q.mass := by rwa [Chart.mass, he]
  have hdim := hQ.dimension hB.le hmass (h.fixed hk hm hs hB hN hQ hξ)
  rwa [show s+m+2-(m:ℝ) = s+2 by ring, hK] at hdim

/-- The dimension obstruction is local to the support of a single chart. -/
theorem MatrixZero.mass_eq_zero (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+2 < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B)
    (hK : dimH P.K < ENNReal.ofReal (s+2)) : P.mass = 0 := by
  by_contra hne
  exact hK.not_ge (h.dimension hk hm hs hB hM hv hd (bot_lt_iff_ne_bot.mpr hne))

/-- In particular, ambient dimension rules out mass when m + k < s + 2. -/
theorem MatrixZero.mass_eq_zero_of_gap (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+2 < s) (hgap : (m:ℝ)+k < s+2) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) : P.mass = 0 := by
  apply h.mass_eq_zero hk hm hs hB hM hv hd
  have hpos : 0 < s+2 := lt_of_le_of_lt (by positivity) hgap
  refine (dimH_mono (subset_univ P.K)).trans_lt ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  have hlt : ((k+m : ℕ) : ℝ) < s+2 := by push_cast; linarith
  simpa only [ENNReal.ofReal_natCast] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt

/-- Below the cap only order zero occurs. Above it, the dimension obstruction
rules out even the first positive chart of any proposed deep chain. -/
theorem MatrixZero.gain (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) : MatrixGain k m j s := by
  intro B M C hB hM hC z hlo hz
  by_cases hs : s ≤ (m:ℝ)+2
  · exact (h B M C hB hM hC z hlo).gain (by linarith)
  intro r
  obtain ⟨hv,hξ,_⟩ := (r.admissible 0).1
  have hd : BoundedDensity (r.P 0) B := ⟨1, by rw [hξ, ENNReal.coe_one, one_smul]⟩
  exact False.elim ((r.mass 0).ne'
    (h.mass_eq_zero_of_gap hk hm (lt_of_not_ge hs) (hr.resolve_left hs) hB hM hv hd))

/-- The matrix return, including the whole range s + 2 > m + k. -/
theorem MatrixZero.matrix_return (h : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ) < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) : MatrixReturn k m j s :=
  (h.gain hk hm hr).matrix_return hk hm hs

/-- The full product with recomputed marginals for every measurable cut. -/
theorem MatrixZero.product (h : MatrixZero k m j s) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2)
    (hB : 0 < B) (hM : 0 < M) (hv : P.Valid j s B M) (hd : BoundedDensity P B) :
    ProductEstimate P s := by
  have hk : 1 ≤ k := by omega
  have hs' := (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt hs
  have he := (h.matrix_return hk hm hs' hr).pairing hk hm
  exact (matrix_steps he ((Nat.cast_nonneg _).trans hs'.le)).product hj hs hB hM hv hd

/-- The simultaneous comparison in the same range as the product. -/
theorem MatrixZero.uniform (h : MatrixZero k m j s) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) :
    UniformComparison k m j s :=
  uniform_given_return hm hj hjk hs (h.matrix_return (by omega) hm
    ((le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt hs) hr)

/-- The label comparison in the same range as the product. -/
theorem MatrixZero.labels (h : MatrixZero k m j s) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) :
    LabelEstimate k m j s :=
  labels_of_uniform (by omega) (lt_of_le_of_lt (by positivity) hs)
    (h.uniform hm hj hjk hs hr)

private theorem short_range (hs : (m:ℝ)+j < s) (hr : k ≤ j+2 ∨ s ≤ (m:ℝ)+2) :
    s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2 := by
  rcases hr with hk | hlow
  · have hk' : (k:ℝ) ≤ j+2 := by exact_mod_cast hk
    exact Or.inr (by linarith)
  exact Or.inl hlow

/-- Proposition 2.1, including the lower log exponent after every joint restriction. -/
theorem product_of_matrix_zero (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : k ≤ j+2 ∨ s ≤ (m:ℝ)+2)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) (h : MatrixZero k m j s) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p :=
  (productEstimate_iff_lowerLogExponent P s).mp
    (h.product hm hj hjk hs (short_range hs hr) hB hM hv hd)

/-- Proposition 4.1 for all weighted families. -/
theorem uniform_of_matrix_zero (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : k ≤ j+2 ∨ s ≤ (m:ℝ)+2) (h : MatrixZero k m j s) :
    UniformComparison k m j s :=
  h.uniform hm hj hjk hs (short_range hs hr)

/-- Corollary 4.2 with the original individual denominator. -/
theorem labels_of_matrix_zero (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : k ≤ j+2 ∨ s ≤ (m:ℝ)+2) (h : MatrixZero k m j s) :
    LabelEstimate k m j s :=
  h.labels hm hj hjk hs (short_range hs hr)

/-- For any H, the point bound may be enlarged to include H − 2. Only matrix
estimates strictly between the proposed bound b and H are used. -/
theorem point_bound_of_matrix_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (b : ℝ)
    (hb : pointBound m j (dimH K).toReal ≤ b) (hH : (dimH K).toReal ≤ b+2)
    (h : ∀ s : ℝ, b < s → s < (dimH K).toReal → MatrixZero k m j s) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal b := by
  obtain ⟨hbj,havg⟩ := max_le_iff.mp hb
  have each (x : ℝ) (hbx : b < x) :
      ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
        dimH (nullSet K j V) ≤ ENNReal.ofReal x := by
    rcases le_or_gt (dimH K).toReal x with hle | hxH
    · exact ae_of_all _ fun V ↦ (null_dimH_le K j V).trans
        ((ENNReal.ofReal_toReal (dimH_finite_E K)).symm.le.trans (ENNReal.ofReal_le_ofReal hle))
    have hx := hbj.trans_lt hbx
    by_contra hfail
    obtain ⟨Q,B,M,hQ,hd⟩ := invariant_selection hK hj x hx hxH hfail
    have hz := h x hbx hxH
    rcases le_or_gt x ((m:ℝ)+2) with hlow | hhigh
    · have hp := hz.product hm hj hjk hx (Or.inl hlow) hQ.bpos hQ.mpos hQ.valid hd
      linarith [hQ.forces K hp.1]
    have hdK := (hz.dimension (by omega) hm hhigh hQ.bpos hQ.mpos hQ.valid hd hQ.nonzero).trans hQ.dim
    linarith [(ENNReal.ofReal_le_iff_le_toReal (dimH_finite_E K)).mp hdK]
  filter_upwards [ae_all_iff.mpr (fun q : {q : ℚ // b < (q:ℝ)} ↦ each q.val q.property)]
    with V hV
  by_contra! hfail
  have hmem : V ∈ exceptional (m := m) (k := k) K j b := hfail
  rw [exceptional_union K j b ((by positivity : 0 ≤ (m:ℝ)+j).trans hbj)] at hmem
  obtain ⟨q,hq⟩ := mem_iUnion.mp hmem
  exact (not_lt.mpr (hV q)) hq

/-- Theorem 1.1 with H ≤ m + j + 2. The full product is needed below the cap,
including when j = 1 and H lies between m + 2 and m + 3. -/
theorem points_of_matrix_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hH : (dimH K).toReal ≤ (m:ℝ)+j+2)
    (h : ∀ s : ℝ, (m:ℝ)+j < s → s < (dimH K).toReal → MatrixZero k m j s) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) := by
  have hb : (m:ℝ)+j ≤ pointBound m j (dimH K).toReal := le_max_left _ _
  exact point_bound_of_matrix_zero K hK hm hj hjk _ le_rfl (hH.trans (add_le_add hb le_rfl))
    fun x hx ↦ h x (hb.trans_lt hx)

/-- For j = 1 the average term alone absorbs H − 2 up to H = m + 4. -/
theorem length_points_of_matrix_zero (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ (m:ℝ)+4)
    (h : ∀ s : ℝ, (m:ℝ)+1 < s → s < (dimH K).toReal → MatrixZero k m 1 s) :
    PointEstimate (m := m) (k := k) K 1 := by
  have havg : ((m:ℝ)+(dimH K).toReal)/2 ≤ pointBound m 1 (dimH K).toReal := le_max_right _ _
  have hb : (m:ℝ)+1 ≤ pointBound m 1 (dimH K).toReal := by simp [pointBound]
  exact point_bound_of_matrix_zero K hK hm le_rfl hk _ le_rfl (by linarith)
    fun x hx ↦ h x (hb.trans_lt hx)

end NullSections
