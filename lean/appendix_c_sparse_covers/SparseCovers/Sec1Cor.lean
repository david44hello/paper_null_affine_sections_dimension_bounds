-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Defs

/-!
# Section 1: Corollary 1.1 from Theorem 3.1

Proves directly (with zero extra assumptions beyond Theorem 3.1) that every point `x ∈ K` whose
affine section `K ∩ (x + V)` has lower box dimension at most `τ` belongs to the recurring-list
section set `X_V(τ)` for the singleton prescription `[N, N]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- The singleton prescription assigning to every `N ≥ i` the single list `{[N, N]}`. -/
def singletonPrescription (i : ℕ) (hi : 1 ≤ i) : Prescription i where
  N₀ := i
  hN₀ := hi
  lists N := {[⟨N, N⟩]}
  card_le N _ := by
    simp only [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  valid N hN L hL := by
    simp only [Finset.mem_singleton] at hL
    subst hL
    refine ⟨?_, ?_⟩
    · intro iv hiv
      simp only [List.mem_singleton] at hiv
      subst hiv
      exact ⟨le_rfl, le_rfl⟩
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
      have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
      have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        div_self hNpos.ne', Real.logb_one, add_zero]
      exact (one_le_div hipos).mpr hiN

/-- The canonical recurrence collection using only the singleton prescription `[N, N]`. -/
def singletonCollection (τ : ℝ) : RecurrenceCollection τ :=
  fun _ _ i hi ↦ ⟨{singletonPrescription i hi}, Set.countable_singleton _⟩

/-- For a compact set `F`, `openBallCoverNumber F r` is finite for every `r > 0`. -/
theorem openBallCoverNumber_lt_top {n : ℕ} {F : Set (E n)} (hF : IsCompact F) {r : ℝ}
    (hr : 0 < r) : openBallCoverNumber F r < ⊤ := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hcov : F ⊆ ⋃ c ∈ F, Metric.ball c (r / 2) := fun x hx ↦
    mem_biUnion hx (Metric.mem_ball_self hr2)
  rcases hF.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hcov with
    ⟨t, _, htfin, htcov⟩
  calc openBallCoverNumber F r
      ≤ (htfin.toFinset.card : ℕ∞) := by
        refine iInf_le_of_le htfin.toFinset (iInf_le_of_le ?_ le_rfl)
        intro x hx
        rcases mem_iUnion₂.mp (htcov hx) with ⟨c, hc, hball⟩
        exact mem_iUnion₂.mpr ⟨c, htfin.mem_toFinset.mpr hc, hball⟩
    _ < ⊤ := ENat.natCast_lt_top _

/-- Existence of a finite open-ball cover realizing `openBallCoverNumber F r`. -/
theorem exists_cover_eq_openBallCoverNumber {n : ℕ} {F : Set (E n)} (hF : IsCompact F) {r : ℝ}
    (hr : 0 < r) :
    ∃ s : Finset (E n), F ⊆ ⋃ c ∈ s, Metric.ball c (r / 2) ∧
      s.card = (openBallCoverNumber F r).toNat := by
  have hlt : openBallCoverNumber F r < ⊤ := openBallCoverNumber_lt_top hF hr
  set k := (openBallCoverNumber F r).toNat
  have hk : openBallCoverNumber F r = (k : ℕ∞) := (ENat.natCast_toNat hlt.ne).symm
  have hlt' : openBallCoverNumber F r < ((k + 1 : ℕ) : ℕ∞) := by
    rw [hk]
    exact_mod_cast Nat.lt_succ_self k
  unfold openBallCoverNumber at hlt'
  simp only [iInf_lt_iff] at hlt'
  rcases hlt' with ⟨s, hscov, hscard⟩
  have hle1 : s.card ≤ k := by
    have : s.card < k + 1 := by exact_mod_cast hscard
    omega
  have hle2 : k ≤ s.card := by
    have h1 : (k : ℕ∞) ≤ (s.card : ℕ∞) := by
      rw [← hk]
      exact iInf_le_of_le s (iInf_le_of_le hscov le_rfl)
    exact_mod_cast h1
  exact ⟨s, hscov, le_antisymm hle1 hle2⟩

/-- `openBallCoverNumber F r` is antitone in `r`. -/
theorem openBallCoverNumber_antitone {n : ℕ} (F : Set (E n)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    openBallCoverNumber F r₂ ≤ openBallCoverNumber F r₁ := by
  refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
  refine iInf_le_of_le s (iInf_le_of_le ?_ le_rfl)
  exact hs.trans (iUnion₂_mono fun c _ ↦ Metric.ball_subset_ball (by linarith))

/-- If `F` is compact and `lowerBoxDim F ≤ τ`, then for every rational `σ > τ` and `i ≥ 1`,
`singletonPrescription i` works at arbitrarily large `N`. -/
theorem lowerBoxSectionSet_subset_recurrenceSectionSet {n : ℕ} (K : Set (E n)) (hK : IsCompact K)
    {τ : ℝ} (hτ : 0 ≤ τ) (V : Submodule ℝ (E n)) :
    lowerBoxSectionSet K τ V ⊆ recurrenceSectionSet K τ (singletonCollection τ) V := by
  intro x ⟨hxK, hxdim⟩
  refine ⟨hxK, fun σ hσ i hi ↦ ⟨singletonPrescription i hi, Set.mem_singleton _, fun M ↦ ?_⟩⟩
  have hF_comp : IsCompact (sectionAt K V x) := by
    have hclosed : IsClosed ((fun v ↦ x + v) '' (V : Set (E n))) := by
      have heq : ((fun v ↦ x + v) '' (V : Set (E n))) = (fun y ↦ y - x) ⁻¹' (V : Set (E n)) := by
        ext y
        simp only [mem_image, mem_preimage, SetLike.mem_coe]
        constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hy; exact ⟨y - x, hy, by abel⟩
      rw [heq]
      exact (V.isClosed_of_finiteDimensional).preimage (continuous_id.sub continuous_const)
    exact hK.inter_right hclosed
  set σ' : ℝ := (τ + (σ : ℝ)) / 2 with hσ'_def
  have hτσ' : τ < σ' := by rw [hσ'_def]; linarith
  have hσ'σ : σ' < (σ : ℝ) := by rw [hσ'_def]; linarith
  have hσ'pos : 0 < σ' := by linarith
  have hgap : 0 < (σ : ℝ) - σ' := by linarith
  have hlt_liminf : lowerBoxDim (sectionAt K V x) < ENNReal.ofReal σ' :=
    lt_of_le_of_lt hxdim ((ENNReal.ofReal_lt_ofReal_iff hσ'pos).mpr hτσ')
  have hfreq : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.log ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ) /
        Real.log (1 / r)) < ENNReal.ofReal σ' :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_liminf
  -- Choose N₀ large enough that N ≥ max M i and 2^{σ'} ≤ 2^{N(σ - σ')}
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (σ' / ((σ : ℝ) - σ'))
  set N_cut : ℕ := max (max M i) (max N₁ 2)
  set δ : ℝ := (2 : ℝ) ^ (-(N_cut : ℤ))
  have hδpos : 0 < δ := by positivity
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo (0 : ℝ) (min δ 1) :=
    Ioo_mem_nhdsGT (lt_min hδpos zero_lt_one)
  obtain ⟨r, hr_bound, hr_mem⟩ := (hfreq.and_eventually hev).exists
  have hr0 : 0 < r := hr_mem.1
  have hrδ : r < δ := lt_of_lt_of_le hr_mem.2 (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le hr_mem.2 (min_le_right _ _)
  -- Choose N ≥ N_cut with 2^{-(N+1)} < r ≤ 2^{-N}
  have hr_inv_gt1 : 1 < 1 / r := (one_lt_div hr0).mpr hr1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv_pos : 0 < Real.log (1 / r) := Real.log_pos hr_inv_gt1
  set N : ℕ := ⌊Real.logb 2 (1 / r)⌋₊
  have hlogb_nonneg : 0 ≤ Real.logb 2 (1 / r) :=
    Real.logb_nonneg (by norm_num) hr_inv_gt1.le
  have hN_le : (N : ℝ) ≤ Real.logb 2 (1 / r) := Nat.floor_le hlogb_nonneg
  have hlt_N1 : Real.logb 2 (1 / r) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_ge_cut : N_cut ≤ N := by
    have h1 : (2 : ℝ) ^ (N_cut : ℤ) < 1 / r := by
      rw [lt_div_iff₀ hr0]
      calc (2 : ℝ) ^ (N_cut : ℤ) * r < (2 : ℝ) ^ (N_cut : ℤ) * δ :=
            mul_lt_mul_of_pos_left hrδ (by positivity)
        _ = 1 := by simp [δ]
    have h2 : (N_cut : ℝ) < Real.logb 2 (1 / r) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      simpa using h1
    exact Nat.le_floor h2.le
  have hN_ge_max : N ≥ max M (singletonPrescription i hi).N₀ :=
    le_trans (le_max_left _ _) hN_ge_cut
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge_cut
  have hN_ge_2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge_cut
  -- Relate r and 2^{-N}: r ≤ 2^{-N} < 2 r
  have hr_le_2N : r ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    have hpow : (2 : ℝ) ^ (N : ℝ) ≤ 1 / r := by
      rw [← Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      exact hN_le
    rw [le_div_iff₀ hr0] at hpow
    calc r = (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ (N : ℤ) * r) := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
            one_mul]
      _ ≤ (2 : ℝ) ^ (-(N : ℤ)) * 1 := by
          gcongr
          simpa using hpow
      _ = (2 : ℝ) ^ (-(N : ℤ)) := mul_one _
  have h2N_lt_2r : (2 : ℝ) ^ (-(N : ℤ)) < 2 * r := by
    have hpow : 1 / r < (2 : ℝ) ^ ((N : ℝ) + 1) := by
      rw [← Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
      exact hlt_N1
    rw [div_lt_iff₀ hr0] at hpow
    have hpow' : 1 < (2 : ℝ) ^ (N : ℤ) * (2 * r) := by
      have heq : (2 : ℝ) ^ ((N : ℝ) + 1) * r = (2 : ℝ) ^ (N : ℤ) * (2 * r) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
        simp [mul_assoc, mul_comm]
      linarith
    calc (2 : ℝ) ^ (-(N : ℤ)) = (2 : ℝ) ^ (-(N : ℤ)) * 1 := (mul_one _).symm
      _ < (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ (N : ℤ) * (2 * r)) := by gcongr
      _ = 2 * r := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
            one_mul]
  -- Extract optimal cover at scale 2^{-N}
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  obtain ⟨s, hscov, hscard⟩ :=
    exists_cover_eq_openBallCoverNumber hF_comp h2N_pos
  -- Bound s.card ≤ N(F, r) ≤ (1/r)^{σ'}
  have hcard_le_Nr : s.card ≤ (openBallCoverNumber (sectionAt K V x) r).toNat := by
    rw [hscard]
    exact ENat.toNat_le_toNat (openBallCoverNumber_antitone _ hr_le_2N)
      (openBallCoverNumber_lt_top hF_comp hr0).ne
  have hNr_bound : (s.card : ℝ) ≤ (1 / r) ^ σ' := by
    by_cases hs0 : s.card = 0
    · simp only [hs0, Nat.cast_zero]; positivity
    · have hNr_pos : (0 : ℝ) < ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero hs0) hcard_le_Nr
      have hratio : Real.log ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ) /
          Real.log (1 / r) < σ' := by
        exact (ENNReal.ofReal_lt_ofReal_iff hσ'pos).mp hr_bound
      have hlog_le : Real.log ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ) ≤
          σ' * Real.log (1 / r) := ((div_lt_iff₀ hlog_inv_pos).mp hratio).le
      have hle_exp : ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ) ≤ (1 / r) ^ σ' := by
        rw [Real.rpow_def_of_pos (by positivity)]
        calc ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ)
            = Real.exp (Real.log ((openBallCoverNumber (sectionAt K V x) r).toNat : ℝ)) :=
              (Real.exp_log hNr_pos).symm
          _ ≤ Real.exp (Real.log (1 / r) * σ') :=
              Real.exp_le_exp.mpr (by linarith)
      exact le_trans (by exact_mod_cast hcard_le_Nr) hle_exp
  -- Now bound s.card * (2^{-N})^σ ≤ 1
  have hcost : (s.card : ℝ) * ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ) ≤ 1 := by
    have h1r : 1 / r ≤ 2 * (2 : ℝ) ^ (N : ℤ) := by
      rw [div_le_iff₀ hr0]
      have h2r : (2 : ℝ) ^ (-(N : ℤ)) ≤ 2 * r := h2N_lt_2r.le
      calc (1 : ℝ) = (2 : ℝ) ^ (N : ℤ) * (2 : ℝ) ^ (-(N : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        _ ≤ (2 : ℝ) ^ (N : ℤ) * (2 * r) := by gcongr
        _ = 2 * (2 : ℝ) ^ (N : ℤ) * r := by ring
    have hpow1 : (1 / r) ^ σ' ≤ (2 : ℝ) ^ σ' * ((2 : ℝ) ^ (N : ℤ)) ^ σ' := by
      calc (1 / r) ^ σ' ≤ (2 * (2 : ℝ) ^ (N : ℤ)) ^ σ' :=
            Real.rpow_le_rpow (by positivity) h1r hσ'pos.le
        _ = (2 : ℝ) ^ σ' * ((2 : ℝ) ^ (N : ℤ)) ^ σ' :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hN_ineq : σ' ≤ (N : ℝ) * ((σ : ℝ) - σ') := by
      have h1 : σ' / ((σ : ℝ) - σ') < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hN_ge_N1)
      exact ((div_lt_iff₀ hgap).mp h1).le
    have hcomb : (2 : ℝ) ^ σ' * ((2 : ℝ) ^ (N : ℤ)) ^ σ' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ) ≤ 1 := by
      have h2a : ((2 : ℝ) ^ (N : ℤ)) ^ σ' = (2 : ℝ) ^ ((N : ℝ) * σ') := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; simp
      have h2b : ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ) = (2 : ℝ) ^ (-(N : ℝ) * (σ : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; simp
      rw [h2a, h2b, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    calc (s.card : ℝ) * ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ)
        ≤ (1 / r) ^ σ' * ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ) := by gcongr
      _ ≤ ((2 : ℝ) ^ σ' * ((2 : ℝ) ^ (N : ℤ)) ^ σ') * ((2 : ℝ) ^ (-(N : ℤ))) ^ (σ : ℝ) := by
          gcongr
      _ ≤ 1 := hcomb
  -- Assemble the finite open-ball cover indexed by Fin s.card
  refine ⟨N, hN_ge_max, [⟨N, N⟩], by simp [singletonPrescription], ?_⟩
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun j ↦ (e j).1, fun _ ↦ (2 : ℝ) ^ (-(N : ℤ)), ?_, ?_, ?_⟩
  · intro j
    exact ⟨h2N_pos, ⟨N, N⟩, by simp, le_rfl, le_rfl⟩
  · intro y hy
    rcases mem_iUnion₂.mp (hscov hy) with ⟨c, hc, hball⟩
    exact mem_iUnion.mpr ⟨e.symm ⟨c, hc⟩, by simpa using hball⟩
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hcost

/-- **Corollary 1.1 (a.e. direction bound)** derived directly from Theorem 3.1. -/
theorem corollary_1_1_ae_of_theorem_3_1 {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (_hτk : τ < k)
    (hthm31 : ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (recurrenceSectionSet K τ (singletonCollection τ) V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2)) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (lowerBoxSectionSet K τ V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) := by
  filter_upwards [hthm31] with V hV
  exact (dimH_mono (lowerBoxSectionSet_subset_recurrenceSectionSet K hK hτ0 V.1)).trans hV

/-- **Corollary 1.1 (exceptional direction bound)** derived directly from Theorem 3.1. -/
theorem corollary_1_1_exceptional_of_theorem_3_1 {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (_hτk : τ < k)
    (_hmb : (m : ℝ) + τ ≤ b) (_hbP : ENNReal.ofReal b < packingDim K)
    (hthm31 : dimH {V : Gr (m + k) k |
        ENNReal.ofReal b < dimH (recurrenceSectionSet K τ (singletonCollection τ) V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal))) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (lowerBoxSectionSet K τ V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) := by
  refine (dimH_mono ?_).trans hthm31
  intro V hV
  exact lt_of_lt_of_le hV
    (dimH_mono (lowerBoxSectionSet_subset_recurrenceSectionSet K hK hτ0 V.1))

end SparseCovers
