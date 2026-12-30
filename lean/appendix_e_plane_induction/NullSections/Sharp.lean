-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.HyperLaw
public import NullSections.NullGraph

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-! ### A compact set of length zero and dimension one

The symmetric Cantor set whose intervals of level n have length 2^(-n)/(n+1). Reading the
binary digits is a map onto [0,1] that is Hölder of every exponent below one. -/

private def sh_len (n : ℕ) : ℝ := (1/2:ℝ)^n / (n+1)
private def sh_jump (n : ℕ) : ℝ := sh_len n - sh_len (n+1)
private def sh_pt (n : ℕ) (b : ℕ → Fin 2) : ℝ := ∑' i, ((b i : ℕ) : ℝ) * sh_jump (n+i)
private def sh_cantor : Set ℝ := range (sh_pt 0)

private lemma sh_len_nonneg (n : ℕ) : 0 ≤ sh_len n := by unfold sh_len; positivity

private lemma sh_gap (n : ℕ) :
    sh_len n - 2 * sh_len (n+1) = (1/2:ℝ)^n / ((n+1)*(n+2)) := by
  unfold sh_len
  push_cast
  rw [pow_succ]
  field_simp
  ring

private lemma sh_jump_nonneg (n : ℕ) : 0 ≤ sh_jump n := by
  have h := sh_gap n
  have h1 := sh_len_nonneg (n+1)
  have h2 : (0:ℝ) ≤ (1/2:ℝ)^n / ((n+1)*(n+2)) := by positivity
  unfold sh_jump
  linarith

private lemma sh_len_le (n : ℕ) : sh_len n ≤ (1/2:ℝ)^n := by
  unfold sh_len
  exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

private lemma sh_hasSum (n : ℕ) : HasSum (fun i ↦ sh_jump (n+i)) (sh_len n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sh_jump_nonneg _)]
  have h (N : ℕ) : ∑ i ∈ Finset.range N, sh_jump (n+i) = sh_len n - sh_len (n+N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, sh_jump, ← add_assoc]; ring
  simp only [h]
  have hz : Tendsto sh_len atTop (𝓝 0) :=
    squeeze_zero sh_len_nonneg sh_len_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hz' : Tendsto (fun N ↦ sh_len (n+N)) atTop (𝓝 0) := by
    simpa only [add_comm n] using (tendsto_add_atTop_iff_nat n).mpr hz
  simpa using tendsto_const_nhds.sub hz'

private lemma sh_term_nonneg (n : ℕ) (b : ℕ → Fin 2) (i : ℕ) :
    0 ≤ ((b i : ℕ) : ℝ) * sh_jump (n+i) := mul_nonneg (Nat.cast_nonneg _) (sh_jump_nonneg _)

private lemma sh_term_le (n : ℕ) (b : ℕ → Fin 2) (i : ℕ) :
    ((b i : ℕ) : ℝ) * sh_jump (n+i) ≤ sh_jump (n+i) := by
  have : ((b i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (b i).2
  exact mul_le_of_le_one_left (sh_jump_nonneg _) this

private lemma sh_summable (n : ℕ) (b : ℕ → Fin 2) :
    Summable (fun i ↦ ((b i : ℕ) : ℝ) * sh_jump (n+i)) :=
  Summable.of_nonneg_of_le (sh_term_nonneg n b) (sh_term_le n b) (sh_hasSum n).summable

private lemma sh_pt_mem (n : ℕ) (b : ℕ → Fin 2) : sh_pt n b ∈ Icc 0 (sh_len n) :=
  ⟨tsum_nonneg (sh_term_nonneg n b), by
    rw [← (sh_hasSum n).tsum_eq]
    exact (sh_summable n b).tsum_le_tsum (sh_term_le n b) (sh_hasSum n).summable⟩

private lemma sh_pt_succ (n : ℕ) (b : ℕ → Fin 2) :
    sh_pt n b = ((b 0 : ℕ) : ℝ) * sh_jump n + sh_pt (n+1) (fun i ↦ b (i+1)) := by
  unfold sh_pt
  rw [(sh_summable n b).tsum_eq_zero_add]
  simp only [add_zero, add_assoc, add_comm 1]

/-- Two points whose digits first differ at position N are separated by the gap of level N. -/
private lemma sh_separated (N : ℕ) : ∀ (n : ℕ) (b c : ℕ → Fin 2), (∀ i < N, b i = c i) →
    b N ≠ c N → sh_len (n+N) - 2 * sh_len (n+N+1) ≤ |sh_pt n b - sh_pt n c| := by
  induction N with
  | zero =>
    intro n b c _ hne
    rw [sh_pt_succ n b, sh_pt_succ n c]
    have hb := sh_pt_mem (n+1) (fun i ↦ b (i+1))
    have hc := sh_pt_mem (n+1) (fun i ↦ c (i+1))
    have hj : sh_jump n = sh_len n - sh_len (n+1) := rfl
    have hcase : ((b 0 : ℕ) = 0 ∧ (c 0 : ℕ) = 1) ∨ ((b 0 : ℕ) = 1 ∧ (c 0 : ℕ) = 0) := by
      have h1 := (b 0).2
      have h2 := (c 0).2
      have h3 : (b 0 : ℕ) ≠ (c 0 : ℕ) := fun h ↦ hne (Fin.ext h)
      omega
    rw [add_zero]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith [hb.1, hb.2, hc.1, hc.2]
    · refine le_trans ?_ (le_abs_self _)
      linarith [hb.1, hb.2, hc.1, hc.2]
  | succ N ih =>
    intro n b c h hne
    rw [sh_pt_succ n b, sh_pt_succ n c, h 0 (Nat.succ_pos N), add_sub_add_left_eq_sub]
    have := ih (n+1) (fun i ↦ b (i+1)) (fun i ↦ c (i+1)) (fun i hi ↦ h (i+1) (by omega)) hne
    have h1 : n + 1 + N = n + (N + 1) := by ring
    rwa [h1] at this

private lemma sh_first_diff {b c : ℕ → Fin 2} (h : b ≠ c) :
    ∃ N, (∀ i < N, b i = c i) ∧ b N ≠ c N := by
  classical
  have hex : ∃ N, b N ≠ c N := Function.ne_iff.mp h
  exact ⟨Nat.find hex, fun i hi ↦ not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

private lemma sh_pt_injective : Function.Injective (sh_pt 0) := by
  intro b c h
  by_contra hne
  obtain ⟨N, h1, h2⟩ := sh_first_diff hne
  have h3 := sh_separated N 0 b c h1 h2
  rw [h, sub_self, abs_zero, sh_gap] at h3
  exact absurd h3 (not_le.mpr (by positivity))

/-- Reading the binary digits. -/
private def sh_read : ℝ → ℝ := Function.extend (sh_pt 0) Real.ofDigits 0

private lemma sh_read_pt (b : ℕ → Fin 2) : sh_read (sh_pt 0 b) = Real.ofDigits b :=
  sh_pt_injective.extend_apply _ _ _

private lemma sh_read_surj : Icc (0:ℝ) 1 ⊆ sh_read '' sh_cantor := by
  intro x hx
  obtain ⟨b, -, hb⟩ := Real.ofDigits_SurjOn one_lt_two hx
  exact ⟨sh_pt 0 b, ⟨b, rfl⟩, (sh_read_pt b).trans hb⟩

private lemma sh_growth {r : ℝ} (hr0 : 0 < r) (hr : r < 1) : ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ,
    (1/2:ℝ)^N ≤ M * ((1/2:ℝ)^N / ((N+1)*(N+2)))^r := by
  let q : ℝ := (1/2:ℝ)^(1-r)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := q)
    (by rwa [abs_of_pos hq0])
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max 1 (B / q^2), le_max_left _ _, fun N ↦ ?_⟩
  have h1 : ((N:ℝ)+2)^2 * q^(N+2) ≤ B := by
    have := hB ⟨N+2, rfl⟩
    simpa using this
  have hD : (1:ℝ) ≤ ((N:ℝ)+1)*(N+2) := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hDr : (((N:ℝ)+1)*(N+2))^r ≤ ((N:ℝ)+2)^2 := by
    calc (((N:ℝ)+1)*(N+2))^r ≤ (((N:ℝ)+1)*(N+2))^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD hr.le
      _ ≤ ((N:ℝ)+2)^2 := by
          rw [Real.rpow_one]; nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hp : (0:ℝ) < (1/2:ℝ)^N := by positivity
  have hqN : ((1/2:ℝ)^N)^(1-r) = q^N := by
    change _ = ((1/2:ℝ)^(1-r))^N
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hsplit : (1/2:ℝ)^N = q^N * ((1/2:ℝ)^N)^r := by
    rw [← hqN, ← Real.rpow_add hp]
    simp
  have hDpos : (0:ℝ) < (((N:ℝ)+1)*(N+2))^r := by positivity
  rw [Real.div_rpow hp.le (by positivity), mul_div_assoc', le_div_iff₀ hDpos]
  have h2 : q^N * (((N:ℝ)+1)*(N+2))^r ≤ B / q^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc q^N * (((N:ℝ)+1)*(N+2))^r * q^2 ≤ q^N * ((N:ℝ)+2)^2 * q^2 := by gcongr
      _ = ((N:ℝ)+2)^2 * q^(N+2) := by ring
      _ ≤ B := h1
  calc (1/2:ℝ)^N * (((N:ℝ)+1)*(N+2))^r
      = (q^N * (((N:ℝ)+1)*(N+2))^r) * ((1/2:ℝ)^N)^r := by
        conv_lhs => rw [hsplit]
        ring
    _ ≤ max 1 (B / q^2) * ((1/2:ℝ)^N)^r := by
        gcongr
        exact h2.trans (le_max_right _ _)

private lemma sh_read_holder {r : ℝ} (hr0 : 0 < r) (hr : r < 1) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ x ∈ sh_cantor, ∀ y ∈ sh_cantor, |sh_read x - sh_read y| ≤ M * |x - y|^r := by
  obtain ⟨M, hM, h⟩ := sh_growth hr0 hr
  refine ⟨M, hM, ?_⟩
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  rw [sh_read_pt, sh_read_pt]
  by_cases hbc : b = c
  · rw [hbc, sub_self, abs_zero]
    positivity
  obtain ⟨N, h1, h2⟩ := sh_first_diff hbc
  have h3 := sh_separated N 0 b c h1 h2
  rw [zero_add, sh_gap] at h3
  calc |Real.ofDigits b - Real.ofDigits c| ≤ (((2:ℕ):ℝ)^N)⁻¹ :=
        Real.abs_ofDigits_sub_ofDigits_le h1
    _ = (1/2:ℝ)^N := by rw [one_div, inv_pow]; norm_num
    _ ≤ _ := h N
    _ ≤ M * |sh_pt 0 b - sh_pt 0 c|^r := by gcongr

private lemma sh_isCompact_cantor : IsCompact sh_cantor := by
  refine isCompact_range (continuous_tsum (u := fun i ↦ sh_jump (0+i)) (fun i ↦ ?_)
    (sh_hasSum 0).summable fun i b ↦ ?_)
  · exact ((continuous_of_discreteTopology (f := fun d : Fin 2 ↦ ((d : ℕ) : ℝ))).comp
      (continuous_apply i)).mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (sh_term_nonneg 0 b i)]
    exact sh_term_le 0 b i

private lemma sh_volume_step (n : ℕ) :
    volume (range (sh_pt n)) ≤ 2 * volume (range (sh_pt (n+1))) := by
  have hsub : range (sh_pt n) ⊆
      range (sh_pt (n+1)) ∪ (fun x ↦ sh_jump n + x) '' range (sh_pt (n+1)) := by
    rintro _ ⟨b, rfl⟩
    rw [sh_pt_succ]
    have hb := (b 0).2
    rcases (show (b 0 : ℕ) = 0 ∨ (b 0 : ℕ) = 1 by omega) with h | h
    · left
      rw [h]
      exact ⟨fun i ↦ b (i+1), by simp⟩
    · right
      rw [h]
      exact ⟨_, ⟨fun i ↦ b (i+1), rfl⟩, by simp⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [image_add_left, measure_preimage_add, two_mul]

private lemma sh_volume_cantor : volume sh_cantor = 0 := by
  have h (n : ℕ) : volume sh_cantor ≤ 2^n * volume (range (sh_pt n)) := by
    induction n with
    | zero => simp [sh_cantor]
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      gcongr
      exact sh_volume_step n
  have h' (n : ℕ) : volume sh_cantor ≤ ENNReal.ofReal (1/((n:ℝ)+1)) := by
    refine (h n).trans ?_
    have h1 : volume (range (sh_pt n)) ≤ ENNReal.ofReal (sh_len n) := by
      refine (measure_mono (range_subset_iff.mpr (sh_pt_mem n))).trans ?_
      rw [Real.volume_Icc, sub_zero]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [show (2:ℝ≥0∞)^n = ENNReal.ofReal (2^n) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sh_len, mul_div_assoc', ← mul_pow]
    norm_num
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht h')

variable {m k : ℕ}

/-! ### Almost every plane is transverse to the vertical space

In each chart the horizontal part of the plane is the image of an affine map in the matrix.
It is invertible for one matrix, hence for almost all of them, because on every line through
that matrix it fails only at reciprocals of eigenvalues. -/

private lemma sh_exists_correction {M Y Y' : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Y'] [Module ℝ Y'] [FiniteDimensional ℝ Y']
    (cc : M →ₗ[ℝ] Y) (dd : Y' →ₗ[ℝ] Y) (hdim : Module.finrank ℝ Y' = Module.finrank ℝ Y)
    (h : LinearMap.range cc ⊔ LinearMap.range dd = ⊤) :
    ∃ A : Y' →ₗ[ℝ] M, Function.Injective (cc ∘ₗ A + dd) := by
  obtain ⟨X, hX⟩ := exists_isCompl (LinearMap.range dd ⊓ LinearMap.range cc)
  let C := X ⊓ LinearMap.range cc
  have hCsup : (LinearMap.range dd ⊓ LinearMap.range cc) ⊔ C = LinearMap.range cc := by
    rw [← sup_inf_assoc_of_le X (inf_le_right : LinearMap.range dd ⊓ LinearMap.range cc ≤ _),
      hX.sup_eq_top, top_inf_eq]
  have hcompl : IsCompl C (LinearMap.range dd) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
    · rw [inf_assoc, inf_comm (LinearMap.range cc), inf_comm X]
      exact hX.inf_eq_bot
    · rw [← h]
      refine sup_le ?_ le_sup_right
      rw [← hCsup]
      exact sup_le (inf_le_left.trans le_sup_right) le_sup_left
  have hfin : Module.finrank ℝ (LinearMap.ker dd) = Module.finrank ℝ C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker dd
    have h2 := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  let e : LinearMap.ker dd ≃ₗ[ℝ] C := LinearEquiv.ofFinrankEq _ _ hfin
  obtain ⟨g, hg⟩ := cc.rangeRestrict.exists_rightInverse_of_surjective cc.range_rangeRestrict
  obtain ⟨p, hp⟩ := (LinearMap.ker dd).subtype.exists_leftInverse_of_injective
    (LinearMap.ker dd).ker_subtype
  have hcg (z : LinearMap.range cc) : cc (g z) = z :=
    congrArg Subtype.val (LinearMap.congr_fun hg z)
  refine ⟨g ∘ₗ Submodule.inclusion inf_le_right ∘ₗ e.toLinearMap ∘ₗ p, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  change cc (g (Submodule.inclusion inf_le_right (e (p y)))) + dd y = 0 at hy
  rw [hcg] at hy
  change ((e (p y) : C) : Y) + dd y = 0 at hy
  have h1 : ((e (p y) : C) : Y) ∈ C ⊓ LinearMap.range dd := by
    refine ⟨(e (p y)).2, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hy, ← map_neg]
    exact ⟨_, rfl⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at h1
  rw [h1, zero_add] at hy
  have h2 : p y = 0 := e.map_eq_zero_iff.mp (Subtype.ext h1)
  have h3 : p y = ⟨y, hy⟩ := LinearMap.congr_fun hp ⟨y, hy⟩
  rw [h2] at h3
  exact (congrArg Subtype.val h3).symm

private lemma sh_finite_line {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (L₀ L₁ : Y →ₗ[ℝ] Y) (h₀ : Function.Injective L₀) :
    {s : ℝ | ¬ Function.Injective (L₀ + s • L₁)}.Finite := by
  let e := LinearEquiv.ofInjectiveEndo L₀ h₀
  let T : Module.End ℝ Y := -(e.symm.toLinearMap ∘ₗ L₁)
  refine (T.finite_hasEigenvalue.preimage inv_injective.injOn).subset fun s hs ↦ ?_
  change ¬ _ at hs
  rw [injective_iff_map_eq_zero] at hs
  push Not at hs
  obtain ⟨y, hy, hy0⟩ := hs
  change L₀ y + s • L₁ y = 0 at hy
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hy
    exact hy0 (h₀ (hy.trans (map_zero L₀).symm))
  have hey : e y = -(s • L₁ y) := eq_neg_of_add_eq_zero_left hy
  have h1 : y = -(s • e.symm (L₁ y)) := by
    rw [← map_smul, ← map_neg, ← hey, e.symm_apply_apply]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := y)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hy0⟩
  change -(e.symm (L₁ y)) = s⁻¹ • y
  conv_rhs => rw [h1]
  rw [smul_neg, smul_smul, inv_mul_cancel₀ hs0, one_smul]

private lemma sh_null_of_lines {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {S : Set F} (hS : MeasurableSet S) (a : F)
    (h : ∀ v, {s : ℝ | a + s • v ∈ S}.Finite) : μ S = 0 := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have h1 : ∀ᵐ v ∂μ, ∀ᵐ s : ℝ, a + s • v ∉ S :=
    ae_of_all _ fun v ↦ measure_eq_zero_iff_ae_notMem.mp ((h v).measure_zero _)
  have hc : Continuous (fun p : F × ℝ ↦ a + p.2 • p.1) := by fun_prop
  have h2 := (Measure.ae_ae_comm (p := fun v s ↦ a + s • v ∉ S)
    (hS.compl.preimage hc.measurable)).mp h1
  obtain ⟨s, hs, hs0⟩ := (h2.and (Measure.ae_ne volume (0:ℝ))).exists
  have h3 : μ ((s • ·) ⁻¹' ((a + ·) ⁻¹' S)) = 0 := measure_eq_zero_iff_ae_notMem.mpr hs
  rw [Measure.addHaar_preimage_smul μ hs0, measure_preimage_add, mul_eq_zero] at h3
  refine h3.resolve_left (ENNReal.ofReal_pos.mpr ?_).ne'
  positivity

private def sh_horizontal (m k : ℕ) (Q : Ortho (m+k)) : Z k m →ₗ[ℝ] E k :=
  LinearMap.fst ℝ (E k) (E m) ∘ₗ (glueMK m k).symm.toLinearEquiv.toLinearMap ∘ₗ
    (orthIso Q).toLinearEquiv.toLinearMap ∘ₗ (glueMK m k).toLinearEquiv.toLinearMap

private lemma sh_horizontal_surjective (m k : ℕ) (Q : Ortho (m+k)) :
    Function.Surjective (sh_horizontal m k Q) := fun y ↦
  ⟨(glueMK m k).symm ((orthIso Q).symm (glueMK m k (y, 0))), by
    change ((glueMK m k).symm (orthIso Q (glueMK m k ((glueMK m k).symm
      ((orthIso Q).symm (glueMK m k (y, 0))))))).1 = y
    rw [ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply]⟩

private def sh_chartMap (Q : Ortho (m+k)) (A : Mat k m) : E k →ₗ[ℝ] E k :=
  (sh_horizontal m k Q ∘ₗ LinearMap.inr ℝ (E k) (E m)) ∘ₗ Matrix.toEuclideanLin A +
    sh_horizontal m k Q ∘ₗ LinearMap.inl ℝ (E k) (E m)

private lemma sh_chartMap_apply (Q : Ortho (m+k)) (A : Mat k m) (y : E k) :
    sh_chartMap Q A y = sh_horizontal m k Q (y, Matrix.toEuclideanLin A y) := by
  change sh_horizontal m k Q (0, _) + sh_horizontal m k Q (y, 0) = _
  rw [← map_add]
  simp

private lemma sh_chart_null (m k : ℕ) (Q : Ortho (m+k)) :
    matrixVolume k m {A | ¬ Function.Injective (sh_chartMap Q A)} = 0 := by
  let cc := sh_horizontal m k Q ∘ₗ LinearMap.inr ℝ (E k) (E m)
  let dd := sh_horizontal m k Q ∘ₗ LinearMap.inl ℝ (E k) (E m)
  have hrange : LinearMap.range cc ⊔ LinearMap.range dd = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    obtain ⟨⟨u, z⟩, rfl⟩ := sh_horizontal_surjective m k Q y
    have : sh_horizontal m k Q (u, z) = cc z + dd u := by
      change _ = sh_horizontal m k Q (0, z) + sh_horizontal m k Q (u, 0)
      rw [← map_add]
      simp
    rw [this]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨u, rfl⟩
  obtain ⟨T₀, hT₀⟩ := sh_exists_correction cc dd rfl hrange
  let Λ : (Fin m → Fin k → ℝ) →ₗ[ℝ] (E k →L[ℝ] E k) :=
    { toFun := fun v ↦ (cc ∘ₗ Matrix.toEuclideanLin (Matrix.of v)).toContinuousLinearMap
      map_add' := fun v w ↦ by
        ext1 y
        change cc (Matrix.toEuclideanLin (Matrix.of v + Matrix.of w) y) = _
        rw [map_add]
        exact map_add cc _ _
      map_smul' := fun s v ↦ by
        ext1 y
        change cc (Matrix.toEuclideanLin (s • Matrix.of v) y) = _
        rw [map_smul]
        exact map_smul cc s _ }
  let Φ : (Fin m → Fin k → ℝ) → (E k →L[ℝ] E k) := fun v ↦ Λ v + dd.toContinuousLinearMap
  have hΦ : Continuous Φ := Λ.continuous_of_finiteDimensional.add continuous_const
  have hopen := hΦ.isOpen_preimage _
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E k) (F := E k))
  let S : Set (Fin m → Fin k → ℝ) := {v | ¬ Function.Injective (sh_chartMap Q (Matrix.of v))}
  have hS : MeasurableSet S := hopen.measurableSet.compl
  have hvol : matrixVolume k m = (volume : Measure (Fin m → Fin k → ℝ)) := Measure.map_id
  rw [hvol]
  let A₀ : Mat k m := Matrix.toEuclideanLin.symm T₀
  have hA₀ : sh_chartMap Q A₀ = cc ∘ₗ T₀ + dd := by
    change cc ∘ₗ Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T₀) + dd = _
    rw [LinearEquiv.apply_symm_apply]
  refine sh_null_of_lines (volume : Measure (Fin m → Fin k → ℝ)) (S := S) hS
    (Matrix.of.symm A₀) fun v ↦ ?_
  have hline (s : ℝ) : sh_chartMap Q (Matrix.of (Matrix.of.symm A₀ + s • v)) =
      (cc ∘ₗ T₀ + dd) + s • (cc ∘ₗ Matrix.toEuclideanLin (Matrix.of v)) := by
    rw [← hA₀]
    change cc ∘ₗ Matrix.toEuclideanLin (A₀ + s • Matrix.of v) + dd =
      (cc ∘ₗ Matrix.toEuclideanLin A₀ + dd) + _
    rw [map_add, map_smul, LinearMap.comp_add, LinearMap.comp_smul]
    abel
  refine (sh_finite_line (cc ∘ₗ T₀ + dd) (cc ∘ₗ Matrix.toEuclideanLin (Matrix.of v)) hT₀).subset
    fun s hs ↦ ?_
  change ¬ _ at hs
  rw [hline] at hs
  exact hs

private lemma sh_transverse (m k : ℕ) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      ∀ v ∈ V.1, (∀ i : Fin k, v (Fin.natAdd m i) = 0) → v = 0 := by
  refine ae_iff.mpr (grassmannian_null_of_chartCover
    (T := fun Q _ ↦ {A | ¬ Function.Injective (sh_chartMap Q A)}) (fun Q A hR ↦ ⟨0, ?_⟩)
    fun Q _ ↦ sh_chart_null m k Q)
  intro hinj
  apply hR
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ hv
  change ∀ i : Fin k, orthIso Q (glueMK m k (y, Matrix.toEuclideanLin A y)) (Fin.natAdd m i) = 0
    at hv
  have hy : sh_chartMap Q A y = 0 := by
    rw [sh_chartMap_apply]
    ext i
    exact hv i
  rw [hinj (hy.trans (map_zero _).symm), map_zero, map_zero]

/-! ### The example -/

private def sh_side (m j i : ℕ) : Set ℝ :=
  if i = m then sh_cantor else if i < m+j then Icc 0 1 else {0}

private def sh_set (m k j : ℕ) : Set (E (m+k)) :=
  {x | ∀ i : Fin (m+k), x i ∈ sh_side m j i}

private lemma sh_isCompact_side (m j i : ℕ) : IsCompact (sh_side m j i) := by
  unfold sh_side
  split_ifs
  · exact sh_isCompact_cantor
  · exact isCompact_Icc
  · exact isCompact_singleton

private lemma sh_isCompact_set (m k j : ℕ) : IsCompact (sh_set m k j) := by
  have h : sh_set m k j = (WithLp.toLp 2) ''
      (univ.pi fun i : Fin (m+k) ↦ sh_side m j i) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨u, hu, rfl⟩ i
      exact hu i (mem_univ i)
  rw [h]
  exact (isCompact_univ_pi fun i : Fin (m+k) ↦ sh_isCompact_side m j i).image (PiLp.continuous_toLp 2 _)

/-- Fill the missing coordinates by zero. -/
private def sh_fill (a b : ℕ) : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) :=
  LinearMap.pi fun i ↦ if h : (i:ℕ) < a then LinearMap.proj ⟨i, h⟩ else 0

private lemma sh_fill_lt {a b : ℕ} (u : Fin a → ℝ) (i : Fin b) (h : (i:ℕ) < a) :
    sh_fill a b u i = u ⟨i, h⟩ := by
  simp [sh_fill, h]

private lemma sh_fill_ge {a b : ℕ} (u : Fin a → ℝ) (i : Fin b) (h : ¬ (i:ℕ) < a) :
    sh_fill a b u i = 0 := by
  simp [sh_fill, h]

private lemma sh_dimH_le (m k j : ℕ) (hj : 1 ≤ j) (hjk : j < k) : dimH (sh_set m k j) ≤ (m:ℝ≥0∞)+j := by
  let Φ : (Fin (m+j) → ℝ) →L[ℝ] E (m+k) :=
    ((EuclideanSpace.equiv (Fin (m+k)) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
      sh_fill (m+j) (m+k)).toContinuousLinearMap
  have hsub : sh_set m k j ⊆ range Φ := by
    intro x hx
    refine ⟨fun i : Fin (m+j) ↦ x ⟨i, by omega⟩, ?_⟩
    ext i
    change sh_fill (m+j) (m+k) _ i = x i
    by_cases h : (i:ℕ) < m+j
    · rw [sh_fill_lt _ _ h]
    · rw [sh_fill_ge _ _ h]
      have := hx i
      rw [sh_side, ite_eq_right (by omega), ite_eq_right h] at this
      exact this.symm
  refine (dimH_mono hsub).trans ((Φ.differentiable.dimH_range_le).trans ?_)
  simp

private lemma sh_abs_le_dist {n : ℕ} (x y : E n) (i : Fin n) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

private lemma sh_dimH_ge (m k j : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    (m:ℝ≥0∞)+j ≤ dimH (sh_set m k j) := by
  let ι : Fin (m+j) → Fin (m+k) := fun i ↦ ⟨i, by omega⟩
  let F : E (m+k) → (Fin (m+j) → ℝ) := fun x i ↦
    if (i:ℕ) = m then sh_read (x (ι i)) else x (ι i)
  have hball : Metric.ball (fun _ ↦ 1/2 : Fin (m+j) → ℝ) (1/2) ⊆ F '' sh_set m k j := by
    intro u hu
    have hu' (i : Fin (m+j)) : u i ∈ Icc (0:ℝ) 1 := by
      have := (dist_pi_lt_iff (by norm_num)).mp (Metric.mem_ball.mp hu) i
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    obtain ⟨t, ht, htu⟩ := sh_read_surj (hu' ⟨m, by omega⟩)
    refine ⟨WithLp.toLp 2 fun i ↦ if (i:ℕ) = m then t else sh_fill (m+j) (m+k) u i,
      fun i ↦ ?_, ?_⟩
    · change (if (i:ℕ) = m then t else sh_fill (m+j) (m+k) u i) ∈ sh_side m j i
      unfold sh_side
      split_ifs with h1 h2
      · exact ht
      · rw [sh_fill_lt _ _ h2]
        exact hu' _
      · exact sh_fill_ge _ _ h2
    · funext i
      change (if (i:ℕ) = m then sh_read (if (i:ℕ) = m then t else _) else
        (if (i:ℕ) = m then t else sh_fill (m+j) (m+k) u (ι i))) = u i
      split_ifs with h1
      · rw [htu]
        exact congrArg u (Fin.ext h1.symm)
      · exact sh_fill_lt u (ι i) i.2
  have hdim : ((m+j : ℕ) : ℝ≥0∞) ≤ dimH (F '' sh_set m k j) := by
    rw [← Real.dimH_ball_pi_fin (fun _ ↦ 1/2 : Fin (m+j) → ℝ) (r := 1/2) (by norm_num)]
    exact dimH_mono hball
  have hholder (r : ℝ≥0) (hr0 : 0 < r) (hr : r < 1) :
      ((m+j : ℕ) : ℝ≥0∞) * r ≤ dimH (sh_set m k j) := by
    obtain ⟨M, hM, hg⟩ := sh_read_holder (r := r) hr0 hr
    have hH : HolderOnWith (Real.toNNReal M) r F (sh_set m k j) := by
      intro x hx y hy
      have hd : dist (F x) (F y) ≤ M * dist x y ^ (r:ℝ) := by
        refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
        have hmono : |x (ι i) - y (ι i)| ^ (r:ℝ) ≤ dist x y ^ (r:ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (sh_abs_le_dist x y (ι i)) r.2
        rw [Real.dist_eq]
        change |(if (i:ℕ) = m then sh_read (x (ι i)) else x (ι i)) -
          (if (i:ℕ) = m then sh_read (y (ι i)) else y (ι i))| ≤ _
        have hxi := hx (ι i)
        have hyi := hy (ι i)
        change _ ∈ sh_side m j i at hxi hyi
        have hi : (i:ℕ) < m+j := i.2
        unfold sh_side at hxi hyi
        split_ifs at hxi hyi ⊢ with h1
        · exact (hg _ hxi _ hyi).trans (by gcongr)
        · have h1 : |x (ι i) - y (ι i)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
          calc |x (ι i) - y (ι i)| = |x (ι i) - y (ι i)| ^ (1:ℝ) := (Real.rpow_one _).symm
            _ ≤ |x (ι i) - y (ι i)| ^ (r:ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1 r.2 (by exact_mod_cast hr.le)
            _ ≤ dist x y ^ (r:ℝ) := hmono
            _ ≤ M * dist x y ^ (r:ℝ) := le_mul_of_one_le_left (by positivity) hM
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]
      change _ ≤ ENNReal.ofReal M * _
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal hd
    have h := hdim.trans (hH.dimH_image_le hr0)
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr0.ne'))
      (Or.inl ENNReal.coe_ne_top)] at h
  have hn : (0:ℝ≥0) < ((m+j : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 0 < m+j)
  have hcast : (m:ℝ≥0∞)+j = (((m+j : ℕ) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  rw [hcast]
  refine ENNReal.le_of_forall_nnreal_lt fun c hc ↦ ?_
  have hc' : c < ((m+j : ℕ) : ℝ≥0) := by exact_mod_cast hc
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h := hholder (c / ((m+j : ℕ) : ℝ≥0)) (div_pos (pos_iff_ne_zero.mpr hc0) hn)
    ((div_lt_one hn).mpr hc')
  have h2 : ((m+j : ℕ) : ℝ≥0∞) * ((c / ((m+j : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = c := by
    rw [show ((m+j : ℕ) : ℝ≥0∞) = (((m+j : ℕ) : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_mul,
      mul_div_cancel₀ _ hn.ne']
  rwa [h2] at h

private lemma sh_section_null (m k j : ℕ) (hj : 1 ≤ j) (hjk : j < k) (V : Gr (m+k) k)
    (hV : ∀ v ∈ V.1, (∀ i : Fin k, v (Fin.natAdd m i) = 0) → v = 0) (x : E (m+k)) :
    Measure.hausdorffMeasure (j : ℝ≥0) (sectionAt (sh_set m k j) V.1 x) = 0 := by
  let P : E (m+k) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i ↦ EuclideanSpace.projₗ (Fin.natAdd m i)
  have hker : LinearMap.ker (P ∘ₗ V.1.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv ↦ Subtype.ext (hV v v.2 fun i ↦ ?_)
    exact congrFun hv i
  obtain ⟨T, hT⟩ := (P ∘ₗ V.1.subtype).exists_leftInverse_of_injective hker
  let G : (Fin j → ℝ) →L[ℝ] E (m+k) :=
    (V.1.subtype ∘ₗ T ∘ₗ sh_fill j k).toContinuousLinearMap
  let S : Set (Fin j → ℝ) := univ.pi fun s ↦ if (s:ℕ) = 0 then sh_cantor else Icc 0 1
  have hS : Measure.hausdorffMeasure (j:ℝ) S = 0 := by
    have h1 := hausdorffMeasure_pi_real (ι := Fin j)
    rw [Fintype.card_fin] at h1
    rw [h1, volume_pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_
    simpa using sh_volume_cantor
  have hlip : LipschitzWith ‖G‖₊ (fun u ↦ G u + (x - (T (P x) : E (m+k)))) := by
    simpa using G.lipschitzWith.add (LipschitzWith.const (x - (T (P x) : E (m+k))))
  have hsub : sectionAt (sh_set m k j) V.1 x ⊆
      (fun u ↦ G u + (x - (T (P x) : E (m+k)))) '' S := by
    rintro z ⟨hz, v, hv, rfl⟩
    have hz' (s : Fin k) : (x + v) (Fin.natAdd m s) ∈ sh_side m j (m+s) := hz (Fin.natAdd m s)
    refine ⟨fun s ↦ (x + v) (Fin.natAdd m ⟨s, by omega⟩), fun s _ ↦ ?_, ?_⟩
    · have h := hz' ⟨s, by omega⟩
      have hs := s.2
      unfold sh_side at h
      dsimp only at h ⊢
      by_cases h0 : (s:ℕ) = 0
      · rw [ite_eq_left (by omega)] at h
        rwa [ite_eq_left h0]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
        rwa [ite_eq_right h0]
    · have hfill : sh_fill j k (fun s ↦ (x + v) (Fin.natAdd m ⟨s, by omega⟩)) = P (x + v) := by
        funext i
        by_cases hi : (i:ℕ) < j
        · rw [sh_fill_lt _ _ hi]
          rfl
        · rw [sh_fill_ge _ _ hi]
          have h := hz' i
          rw [sh_side, ite_eq_right (by omega), ite_eq_right (by omega)] at h
          exact h.symm
      change (T (sh_fill j k _) : E (m+k)) + (x - (T (P x) : E (m+k))) = x + v
      have hTv : T (P v) = ⟨v, hv⟩ := LinearMap.congr_fun hT ⟨v, hv⟩
      rw [hfill, map_add, map_add, hTv, Submodule.coe_add]
      abel
  refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ?_)
  refine (hlip.hausdorffMeasure_image_le (NNReal.coe_nonneg _) S).trans ?_
  rw [NNReal.coe_natCast, hS, mul_zero]

/-- The estimate m+j cannot be lowered: a compact set of dimension m+j all of whose points
lie on null sections for almost every plane. -/
theorem sharp_set (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m+k)), IsCompact K ∧ dimH K = (m:ℝ≥0∞)+j ∧
      ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m), nullSet K j V = K := by
  refine ⟨sh_set m k j, sh_isCompact_set m k j,
    le_antisymm (sh_dimH_le m k j hj hjk) (sh_dimH_ge m k j hj hjk), ?_⟩
  filter_upwards [sh_transverse m k] with V hV
  exact Subset.antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ⟨hx, sh_section_null m k j hj hjk V hV x⟩

end NullSections
