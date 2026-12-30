-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MaxRank

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Simultaneous estimates on the rows of a maximal minor -/

namespace MaxRank

open MinorAlgebra

variable {X W : Type*} [MeasurableSpace X]

/-- At a single scale each row costs at most `b` in mass for each of the two
tests. Intersecting with the prescribed support costs no mass. -/
private theorem trim_rows {ι : Type*} [Fintype ι] {ν : Measure X} [IsFiniteMeasure ν]
    {B T : Set X} (hB : MeasurableSet B) (hT : MeasurableSet T) (ht : ∀ᵐ x ∂ν, x ∈ T)
    {b t : ℝ} (hb : 0 < b) (hpos : 0 < t)
    (hm : (1 + (Fintype.card ι : ℝ) * 2) * b ≤ ν.real B)
    {F G : ι → X → ℝ} (hFm : ∀ r, Measurable (F r)) (hGm : ∀ r, Measurable (G r))
    (hF : ∀ r, Integrable (fun x ↦ |F r x|) ν ∧ (∫ x, |F r x| ∂ν) ≤ t * b)
    (hG : ∀ r, Integrable (fun x ↦ G r x ^ 2) ν ∧ (∫ x, G r x ^ 2 ∂ν) ≤ b⁻¹) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ T ∧ ENNReal.ofReal b ≤ ν S ∧
      ∀ x ∈ S, x ∈ B ∧ ∀ r, |F r x| ≤ t ∧ G r x ≤ b⁻¹ := by
  let E (r : ι) := {x | t < |F r x|} ∪ {x | b⁻¹ < G r x}
  have hE (r : ι) : MeasurableSet (E r) := by
    refine MeasurableSet.union (measurableSet_lt measurable_const ?_)
      (measurableSet_lt measurable_const (hGm r))
    simpa only [Real.norm_eq_abs] using (hFm r).norm
  have hcost (r : ι) : ν.real (E r) ≤ 2 * b := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (fun _ ↦ abs_nonneg _))
        (hF r).1 t
      refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left (h.trans (hF r).2) hpos)
      exact fun x hx ↦ (show t < |F r x| from hx).le
    · have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (fun _ ↦ sq_nonneg _))
        (hG r).1 (b⁻¹ ^ 2)
      refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left
        (h.trans ((hG r).2.trans_eq ?_)) (sq_pos_of_pos (inv_pos.mpr hb)))
      · exact fun _ hx ↦ pow_le_pow_left₀ (inv_pos.mpr hb).le (le_of_lt hx) 2
      · rw [sq, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  refine ⟨(B \ ⋃ r, E r) ∩ T, (hB.diff (MeasurableSet.iUnion hE)).inter hT,
    inter_subset_right, ?_, ?_⟩
  · rw [measure_inter_conull (show ν Tᶜ = 0 from ae_iff.mp ht),
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    have hsum : ν.real (⋃ r, E r) ≤ (Fintype.card ι : ℝ) * (2 * b) := by
      refine (measureReal_iUnion_fintype_le E).trans
        ((Finset.sum_le_sum (fun r _ ↦ hcost r)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change b ≤ ν.real (B \ ⋃ r, E r)
    refine le_trans ?_ (le_measureReal_sdiff (measure_ne_top _ _))
    linarith only [hsum, hm]
  rintro x ⟨⟨hx, hxe⟩, _⟩
  refine ⟨hx, fun r ↦ ?_⟩
  have hr : x ∉ E r := fun he ↦ hxe (mem_iUnion.mpr ⟨r, he⟩)
  exact ⟨le_of_not_gt fun h ↦ hr (.inl h), le_of_not_gt fun h ↦ hr (.inr h)⟩

variable {k : ℕ} {J : ℕ → ℕ} {μ : ℕ → Measure X} [∀ i, IsFiniteMeasure (μ i)]
  {V : ℕ → W → X → Row k} {F G : ℕ → W → X → ℝ}

/-- Keep a maximal minor and its first head large on a measurable set where
every selected weight passes the previous derivative and gauge tests.
The extension estimate still holds on the original sequence, uniformly in
the old and new weights. The support `T` may vary with the scale.

For each small exponent `e`, use persistence at `e / 2` to pay for the two
exceptional sets per row at `e`. Choosing the scales after these estimates
hold gives all the conclusions at every index of the subsequence. -/
theorem select_good_of_l1 (hJ : Tendsto J atTop atTop)
    (hm : Slow J (fun i ↦ (μ i).real univ))
    (hs : ∀ j, SlowSquare J μ (fun i w x ↦ V i w x j))
    (hf : ¬∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop, ∀ w,
      (∫ x, |V i w x none| ∂μ i) ≤ side (J i) ^ d)
    (hv : ∀ i w j, Measurable (fun x ↦ V i w x j))
    (hFm : ∀ i w, Measurable (F i w)) {c : ℝ} (hc : 0 < c)
    (hF : ∀ᶠ i in atTop, ∀ w, Integrable (fun x ↦ |F i w x|) (μ i) ∧
      (∫ x, |F i w x| ∂μ i) ≤ side (J i) ^ c)
    (hGm : ∀ i w, Measurable (G i w)) (hG : SlowSquare J μ G)
    (T : ℕ → Set X) (hTm : ∀ i, MeasurableSet (T i)) (hT : ∀ i, ∀ᵐ x ∂μ i, x ∈ T i) :
    ∃ h ≤ k, ∃ s : Fin h → Fin k, Function.Injective s ∧
      Selection J μ V unrestricted s ∧ Selection J μ V head s ∧ GlobalExtensions J μ V s ∧
      ∃ (φ : ℕ → ℕ) (u : ℕ → Fin (h + 1) → W) (S : ℕ → Set X) (b A : ℕ → ℝ),
        StrictMono φ ∧ Slow (J ∘ φ) (fun n ↦ (b n)⁻¹) ∧ Slow (J ∘ φ) A ∧
        ∀ n, 0 < b n ∧ 1 ≤ A n ∧ A n = (b n)⁻¹ ∧
          MeasurableSet (S n) ∧ S n ⊆ T (φ n) ∧ ENNReal.ofReal (b n) ≤ μ (φ n) (S n) ∧
          ∀ x ∈ S n, b n ≤ |V (φ n) (u n 0) x none| ∧
            b n ≤ |(minor (rows V (φ n) (u n) x) s).det| ∧
            ∀ r, |F (φ n) (u n r) x| ≤ side (J (φ n)) ^ (c / 2) ∧
              G (φ n) (u n r) x ≤ A n := by
  obtain ⟨h, hk, s, hs', p, q, hext⟩ := select_global_of_l1 hJ hm hs hf
  let e (n : ℕ) := min (c / 2) (1 / ((n : ℝ) + 1))
  have he (n : ℕ) : 0 < e n := lt_min (half_pos hc) (by positivity)
  let C := 1 + (Fintype.card (Fin (h + 1)) : ℝ) * 2
  have ready (n : ℕ) := (q.large _ (half_pos (he n))).and_eventually
    (hF.and ((hG _ (he n)).and (hJ.eventually
      (absorb_constant (C := C) (half_lt_self (he n))))))
  obtain ⟨φ, hφ, hsel⟩ := extraction_forall_of_frequently ready
  choose u hu using fun n ↦ (hsel n).1
  let b (n : ℕ) := side (J (φ n)) ^ e n
  have hb (n : ℕ) : 0 < b n := Real.rpow_pos_of_pos (side_pos _) _
  have hslow : Slow (J ∘ φ) (fun n ↦ (b n)⁻¹) := by
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn
    rw [abs_of_pos (inv_pos.mpr (hb n))]
    unfold b
    rw [← Real.rpow_neg (side_pos _).le]
    exact Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _)
      (neg_le_neg ((min_le_right _ _).trans (le_of_lt hn)))
  have htrim (n : ℕ) : ∃ S : Set X, MeasurableSet S ∧ S ⊆ T (φ n) ∧
      ENNReal.ofReal (b n) ≤ μ (φ n) S ∧ ∀ x ∈ S,
        x ∈ largeSet V head (φ n) s (u n) (b n) ∧
        ∀ r, |F (φ n) (u n r) x| ≤ side (J (φ n)) ^ (c / 2) ∧
          G (φ n) (u n r) x ≤ (b n)⁻¹ := by
    obtain ⟨hFn, hGn, hC⟩ := (hsel n).2
    have ht := side_pos (J (φ n))
    have ht' := side_le_one (J (φ n))
    refine trim_rows (measurableSet_largeSet (hv (φ n)) s (u n) (b n))
      (hTm _) (hT _) (hb n) (Real.rpow_pos_of_pos ht (c / 2)) ?_
      (fun r ↦ hFm (φ n) (u n r)) (fun r ↦ hGm (φ n) (u n r)) ?_ ?_
    · have hle : b n ≤ side (J (φ n)) ^ (e n / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht' (half_le_self (he n).le)
      refine hC.trans (((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
        (hu n)).trans (measureReal_mono ?_))
      exact fun _ hx ↦ ⟨hle.trans hx.1, hle.trans hx.2⟩
    · intro r
      obtain ⟨hi, hbound⟩ := hFn (u n r)
      refine ⟨hi, hbound.trans ?_⟩
      unfold b
      rw [← Real.rpow_add ht]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht'
        ((add_le_add_right (min_le_left _ _) _).trans_eq (add_halves c))
    · intro r
      simpa only [b, Real.rpow_neg ht.le] using hGn (u n r)
  choose S hS using htrim
  refine ⟨h, hk, s, hs', p, q, hext, φ, u, S, b, fun n ↦ (b n)⁻¹, hφ, hslow, hslow, ?_⟩
  intro n
  obtain ⟨hmS, hsub, hmass, hpt⟩ := hS n
  refine ⟨hb n, ?_, rfl, hmS, hsub, hmass, fun x hx ↦ ?_⟩
  · exact (one_le_inv₀ (hb n)).mpr (Real.rpow_le_one (side_pos _).le (side_le_one _) (he n).le)
  · obtain ⟨⟨hhead, hdet⟩, hall⟩ := hpt x hx
    exact ⟨hhead, hdet, hall⟩

end MaxRank

end NullSections
