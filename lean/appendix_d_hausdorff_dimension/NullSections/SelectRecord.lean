-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Pairing
public import NullSections.OneRecord

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### The depth and the clipping threshold -/

private theorem record_side_pow (n : ℕ) : side n = ((2 : ℝ)⁻¹) ^ n := by
  rw [side, zpow_neg, zpow_natCast, inv_pow]

private theorem record_side_anti : StrictAnti side := by
  intro i j hij
  rw [record_side_pow, record_side_pow]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij

private theorem record_side_mul (L n : ℕ) : side (L*n) = side n ^ (L : ℝ) := by
  rw [Real.rpow_natCast, record_side_pow, record_side_pow, ← pow_mul, Nat.mul_comm]

/-- The floor is small enough even at the finest level. -/
private theorem record_floor {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) (M₀ : ℝ) (L : ℕ) :
    ∃ b : ℕ, ∀ᶠ n in atTop, 1 < side n ^ (-δ) ∧
      ∀ i ≤ L*n, M₀ ^ 2 / (side n ^ (-δ)) ^ b ≤ side n ^ (-δ) * side i ^ z := by
  obtain ⟨b, hb⟩ := exists_nat_gt ((L : ℝ) * z / δ)
  have he : (L : ℝ) * z < δ * b := (div_lt_iff₀' hδ).mp hb
  refine ⟨b, ?_⟩
  filter_upwards [absorb_constant (C := M₀ ^ 2) he,
    tendsto_side.eventually (gt_mem_nhds zero_lt_one)] with n hn hsmall
  have ht := side_pos n
  have hbin := Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht hsmall (neg_lt_zero.mpr hδ)
  refine ⟨hbin, fun i hi ↦ ?_⟩
  calc
    _ = M₀ ^ 2 * side n ^ (δ * b) := by
      rw [Real.rpow_neg ht.le, inv_pow, div_inv_eq_mul, Real.rpow_mul_natCast ht.le]
    _ ≤ side n ^ ((L : ℝ) * z) := hn
    _ = side (L*n) ^ z := by rw [record_side_mul, Real.rpow_mul ht.le]
    _ ≤ side i ^ z := Real.rpow_le_rpow (side_pos _).le (record_side_anti.antitone hi) hz
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (side_pos i).le z) hbin.le

/-! ### Absorbing the record count and the exceptional set -/

private def recordCount (L b n : ℕ) : ℕ := (L*n + 1) * (L*n + 2) ^ (2*b)

private theorem recordCount_le (L b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (recordCount L b n : ℝ) ≤ ((L : ℝ) + 2) ^ (2*b+1) * (n : ℝ) ^ (2*b+1) := by
  have h : L*n + 2 ≤ (L + 2)*n := by rw [add_mul]; omega
  rw [← mul_pow]
  norm_cast
  rw [pow_succ', recordCount]
  exact Nat.mul_le_mul (le_trans (by omega : L*n + 1 ≤ L*n + 2) h)
    (Nat.pow_le_pow_left h _)

/-- Eventually the product exception and the cost of all record fibers together
fit within the bad-set threshold. Each uses at most half of it. -/
private theorem record_budget {t c η : ℝ} (ht : c < t) (hη : c < η) (L b : ℕ) :
    ∀ᶠ n in atTop, side n ^ t + (recordCount L b n : ℝ) * side n ^ η ≤ side n ^ c := by
  let d := 2*b+1
  let C := ((L : ℝ) + 2) ^ d
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * side n ^ (η - c)) atTop (𝓝 0) := by
    have hgeo := tendsto_pow_const_mul_const_pow_of_lt_one d
      (r := ((2 : ℝ)⁻¹) ^ (η - c)) (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hη))
    simpa only [record_side_pow, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2⁻¹)] using hgeo
  have hlim' := hlim.const_mul (2*C)
  rw [mul_zero] at hlim'
  filter_upwards [hlim'.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1,
    absorb_constant (C := 2) ht] with n hn hn1 hex
  have hr := side_pos n
  have hp : 2 * ((recordCount L b n : ℝ) * side n ^ η) ≤ side n ^ c := by
    calc
      _ ≤ 2 * (C * (n : ℝ) ^ d * side n ^ η) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (recordCount_le L b hn1)
          (by positivity)) (by norm_num)
      _ = 2*C * ((n : ℝ) ^ d * side n ^ (η - c)) * side n ^ c := by
        rw [show side n ^ η = side n ^ (η-c) * side n ^ c by
          rw [← Real.rpow_add hr, sub_add_cancel]]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hn.le
  linarith

/-- Compare the masses directly, without division by the total mass. -/
private theorem record_mass {n L b : ℕ} {t c η : ℝ} {U V W : ℝ≥0∞}
    (hcost : side n ^ t + (recordCount L b n : ℝ) * side n ^ η ≤ side n ^ c)
    (hlarge : ENNReal.ofReal (side n ^ c) * U < V)
    (hcover : V ≤ ENNReal.ofReal (side n ^ t) * U + (recordCount L b n : ℝ≥0∞) * W) :
    ENNReal.ofReal (side n ^ η) * U ≤ W := by
  have hr := side_pos n
  by_contra! h
  apply hlarge.not_ge
  calc
    V ≤ _ := hcover
    _ ≤ ENNReal.ofReal (side n ^ t) * U + (recordCount L b n : ℝ≥0∞) *
        (ENNReal.ofReal (side n ^ η) * U) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← add_mul]
      apply mul_le_mul_left
      have he := ENNReal.ofReal_le_ofReal hcost
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)] at he
      simpa using he

/-! ### Measurable choice and the chart bounds -/

/-- Choose a witnessing index measurably on the union, with arbitrary default outside. -/
private theorem record_choice {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    (A : Fin (J+1) → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ g : Ω → Fin (J+1), Measurable g ∧ ∀ p ∈ ⋃ i, A i, p ∈ A (g p) := by
  classical
  have aux (s : Finset (Fin (J+1))) :
      ∃ g : Ω → Fin (J+1), Measurable g ∧ ∀ p, (∃ i ∈ s, p ∈ A i) → p ∈ A (g p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, measurable_const, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g, hg, h⟩ := ih
      refine ⟨fun p ↦ if p ∈ A i then i else g p, Measurable.ite (hA i) measurable_const hg, ?_⟩
      rintro p ⟨j, hj, hp⟩
      change p ∈ A (if p ∈ A i then i else g p)
      split
      · assumption
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · contradiction
        exact h p ⟨j, hj, hp⟩
  obtain ⟨g, hg, h⟩ := aux Finset.univ
  refine ⟨g, hg, fun p hp ↦ h p ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact ⟨i, Finset.mem_univ _, hi⟩

variable {k m j : ℕ} {R : ClassOf k m} {s B M : ℝ}

private theorem record_q_meas (P : Chart k m) (i : ℕ) : Measurable (P.q i) :=
  ((measurable_of_countable (fun q ↦ P.avg (spatialCube i q))).comp
    ((measurable_spatialCell i).comp measurable_snd)).ennreal_toReal

private theorem record_f_meas (P : Chart k m) (i : ℕ) : Measurable (P.f i) := by
  have hf : Measurable (fun p : Mat k m × ((Fin k → ℤ) × (Fin m → ℤ)) ↦
      P.σ p.1 (spatialCube i p.2)) :=
    measurable_from_prod_countable_left fun q ↦ P.σ.measurable_coe (measurableSet_spatialCube i q)
  exact (hf.comp (measurable_fst.prodMk
    ((measurable_spatialCell i).comp measurable_snd))).ennreal_toReal

private theorem record_product_meas (P : Chart k m) (i : ℕ) :
    Measurable (P.product i) := by
  have hp : Measurable (fun p : Mat k m × (Fin m → ℤ) ↦
      P.out p.1 (outputCube i p.2)) :=
    measurable_from_prod_countable_left fun q ↦ P.out.measurable_coe (measurableSet_outputCube i q)
  exact (record_q_meas P i).mul (hp.comp (measurable_fst.prodMk
    ((measurable_outputCell i).comp continuous_PA.measurable))).ennreal_toReal

private theorem record_q_bound (H : Common R j s B M) {n : ℕ} {P : Chart k m}
    (hP : R n P) (p : Sample k m) (i : ℕ) : P.q i p ≤ max M (M*M) := by
  have hM := H.pos
  have hmass : P.avg univ ≤ ENNReal.ofReal (M*M) := by
    rw [P.avg_apply MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _A, ENNReal.ofReal M ∂P.ξ := lintegral_mono_ae (H.valid n P hP).bounded
      _ ≤ _ := by
        rw [lintegral_const, ENNReal.ofReal_mul hM.le]
        exact mul_le_mul_right (H.law n P hP) _
  exact le_trans (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM.le hM.le)
    ((measure_mono (subset_univ _)).trans hmass)) (le_max_right _ _)

/-- Pull the a.e. individual mass bound back to a measurable, full joint measure set. -/
private theorem record_output_bound (H : Common R j s B M) {n : ℕ} {P : Chart k m}
    (hP : R n P) :
    ∃ G : Set (Sample k m), MeasurableSet G ∧ (∀ᵐ p ∂P.joint, p ∈ G) ∧
      ∀ p ∈ G, ∀ i, 0 ≤ P.pOut i p ∧ P.pOut i p ≤ max M (M*M) := by
  let U := {A | P.σ A univ ≤ ENNReal.ofReal M}
  have hU : MeasurableSet U := (P.σ.measurable_coe MeasurableSet.univ) measurableSet_Iic
  refine ⟨Prod.fst ⁻¹' U, measurable_fst hU, ?_, ?_⟩
  · change Prod.fst ⁻¹' U ∈ ae P.joint
    rw [mem_ae_iff, Chart.joint, jointSpatialMeasure_apply P.ξ P.σ (measurable_fst hU).compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [(H.valid n P hP).bounded] with A hA
    have he : Prod.mk A ⁻¹' ((Prod.fst ⁻¹' U : Set (Sample k m))ᶜ) = ∅ := by
      ext x; simp [U, hA]
    rw [he, measure_empty]
    rfl
  intro p hp i
  refine ⟨ENNReal.toReal_nonneg, le_trans ?_ (le_max_left _ _)⟩
  apply ENNReal.toReal_le_of_le_ofReal H.pos.le
  refine (measure_mono (subset_univ _)).trans ?_
  have hmeas : Measurable (PA p.1) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change (P.σ p.1).map (PA p.1) univ ≤ ENNReal.ofReal M
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
  exact hp

/-! ### Candidates for a record -/

/-- Cover the bad samples up to the product exception and a null set. The map `g`
records a violating level. The minimum makes the level legal even for an empty fiber. -/
private theorem record_candidates (H : Common R j s B M) {n D L : ℕ} {P : Chart k m}
    (hP : R n P) (hL : D ≤ L) (ε a δ z : ℝ) :
    ∃ S : Set (Sample k m), MeasurableSet S ∧
      P.joint (P.bad n D ε a) ≤ P.joint (P.badProd n L δ z) + P.joint S ∧
      (∀ p ∈ S, ∀ i, 0 ≤ P.pOut i p ∧ P.pOut i p ≤ max M (M*M)) ∧
      (∀ p ∈ S, ∀ i : Fin (L*n+1), P.product i p ≤ side n ^ (-δ) * side i ^ z) ∧
      ∃ g : Sample k m → Fin (L*n+1), Measurable g ∧
        ∀ i, ∃ l ≤ D*n, ∀ p ∈ S, g p = i →
          side n ^ (-ε) * side l ^ a * P.f l p < P.product l p := by
  let level (i : Fin (L*n+1)) := min i.val (D*n)
  let A (i : Fin (L*n+1)) := {p |
    side n ^ (-ε) * side (level i) ^ a * P.f (level i) p < P.product (level i) p}
  have hA (i) : MeasurableSet (A i) :=
    measurableSet_lt (measurable_const.mul (record_f_meas P _)) (record_product_meas P _)
  have hbad : P.bad n D ε a ⊆ ⋃ i, A i := by
    rintro p ⟨l, hl, hp⟩
    rw [← record_side_mul] at hl
    have hle : l ≤ D*n := le_of_not_gt fun h ↦ hl.not_gt (record_side_anti h)
    let i : Fin (L*n+1) := ⟨l, Nat.lt_succ_of_le (hle.trans (Nat.mul_le_mul_right n hL))⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [A, level, i, min_eq_left hle, Set.mem_ofPred_eq] using hp
  obtain ⟨G, hG, hfull, hout⟩ := record_output_bound H hP
  let T (i : Fin (L*n+1)) := {p | P.product i p ≤ side n ^ (-δ) * side i ^ z}
  have hT (i) : MeasurableSet (T i) := measurableSet_le (record_product_meas P _) measurable_const
  let S := ((⋃ i, A i) ∩ G) ∩ ⋂ i, T i
  have hS : MeasurableSet S :=
    ((MeasurableSet.iUnion hA).inter hG).inter (MeasurableSet.iInter hT)
  obtain ⟨g, hg, hchoice⟩ := record_choice A hA
  refine ⟨S, hS, ?_, fun p hp ↦ hout p hp.1.2, fun p hp ↦ mem_iInter.mp hp.2, g, hg, ?_⟩
  · refine le_trans (measure_mono_ae ?_) (measure_union_le (P.badProd n L δ z) S)
    filter_upwards [hfull] with p hp hb
    by_cases he : p ∈ P.badProd n L δ z
    · exact Or.inl he
    refine Or.inr ⟨⟨hbad hb, hp⟩, mem_iInter.mpr fun i ↦ ?_⟩
    exact le_of_not_gt fun h ↦ he ⟨i, by
      rw [← record_side_mul]
      exact record_side_anti.antitone (Nat.le_of_lt_succ i.isLt), h⟩
  · intro i
    refine ⟨level i, min_le_right _ _, ?_⟩
    rintro p hp rfl
    exact hchoice p hp.1.1

/-! ### Selection on one scale -/

/-- A large bad set yields a large piece with one violating level and controlled
cross products. Half the loss goes to the product tail and half to rounding. -/
theorem select_record {k m j : ℕ} {R : ClassOf k m} {s B M z a ε η : ℝ} {D L : ℕ}
    (H : Common R j s B M) (hz : 0 ≤ z) (hA : ProductTail R z) (hD : 1 ≤ D)
    (hL : D ≤ L) (hε : 0 < ε) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ P, R n P →
      ENNReal.ofReal (side n ^ c) * P.mass < P.joint (P.bad n D ε a) →
      ∃ S : Set (Sample k m), MeasurableSet S ∧
        ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S ∧
        Cross P S (L*n) (side n ^ (-η)) z ∧
        ∃ l ≤ D*n, ∀ p ∈ S, side n ^ (-ε) * side l ^ a * P.f l p < P.product l p := by
  let δ := η/2
  have hδ : 0 < δ := half_pos hη
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hD.trans hL
  obtain ⟨t, ht, htail⟩ := hA L δ hL' hδ
  obtain ⟨c, hc, hsmall⟩ := exists_between (lt_min hε (lt_min ht hη))
  obtain ⟨hct, hcη⟩ := lt_min_iff.mp (lt_min_iff.mp hsmall).2
  let M₀ := max M (M*M)
  have hM₀ : 0 < M₀ := H.pos.trans_le (le_max_left _ _)
  obtain ⟨b, hb⟩ := record_floor hδ hz M₀ L
  refine ⟨c, hc, ?_⟩
  filter_upwards [htail, hb, record_budget hct hcη L b] with n hn hbin hcost P hP hlarge
  obtain ⟨S, hS, hcover, hout, hprod, g, hg, hchoice⟩ :=
    record_candidates H hP hL ε a δ z
  let Q (p : Sample k m) (i : Fin (L*n+1)) := P.q i p
  have hQ : Measurable Q := measurable_pi_iff.mpr fun i ↦ record_q_meas P i
  have hanti (p) : Antitone (Q p) := fun _ _ hij ↦ P.q_antitone p hij
  obtain ⟨T, hT, hTS, ⟨i, hi⟩, hmass, _, hcross⟩ :=
    exists_large_spatialRecord_mul P.joint hS hg hQ hanti hM₀ hbin.1 b
      (fun p _ i ↦ record_q_bound H hP p i)
      (P := fun p i ↦ P.pOut i p) (F := fun i ↦ side n ^ (-δ) * side i ^ z)
      (fun p hp i ↦ hout p hp i) hprod
      (fun _ _ i ↦ hbin.2 i (Nat.le_of_lt_succ i.isLt))
  obtain ⟨l, hl, hviol⟩ := hchoice i
  refine ⟨T, hT, record_mass hcost hlarge ?_, ?_, l, hl,
    fun p hp ↦ hviol p (hTS hp) (hi p hp)⟩
  · exact hcover.trans (add_le_add (hn P hP) hmass)
  intro x hx y hy r hr
  have h := hcross x hx y hy ⟨r, Nat.lt_succ_of_le hr⟩
  have he : side n ^ (-δ) * side n ^ (-δ) = side n ^ (-η) := by
    rw [← Real.rpow_add (side_pos n), show -δ + -δ = -η by unfold δ; ring]
  rw [← he, mul_assoc]
  exact h

end NullSections
