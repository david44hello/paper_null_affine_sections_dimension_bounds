-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies
public import NullSections.MatrixSplit
public import NullSections.Size
public import NullSections.Density

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

attribute [local instance] matrixVolume_isAddHaarMeasure

private theorem ts_sh_secondCountable (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private theorem ts_sh_locallyCompact (k m : ℕ) : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

private theorem ts_sh_sigmaCompact (k m : ℕ) : SigmaCompactSpace (Mat k m) :=
  inferInstanceAs (SigmaCompactSpace (Fin m → Fin k → ℝ))

attribute [local instance] ts_sh_secondCountable ts_sh_locallyCompact ts_sh_sigmaCompact

private theorem ts_sh_box_pos (k m : ℕ) {B : ℝ} (hB : 0 < B) :
    0 < matrixVolume k m (matBox k m B) := by
  apply Measure.measure_pos_of_mem_nhds (matrixVolume k m) (x := 0)
  refine mem_of_superset (Metric.closedBall_mem_nhds (0 : Mat k m) hB) fun A hA i j => ?_
  rw [mem_closedBall_zero_iff] at hA
  exact (Matrix.norm_apply_le_norm A).trans hA

/-! ### Fresh columns -/

private theorem ts_sh_replace_twice {k m l : ℕ} (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (C : Mat l m) :
    replaceColumns (replaceColumns A U C) U (freeColumns hl A U) = A := by
  have h : (Matrix.of fun i (j : Fin k) =>
      if hj : j.val < l then freeColumns hl A U i ⟨j.val, hj⟩
      else (replaceColumns A U C * U.val) i j) = A * U.val := by
    rw [replaceColumns, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]
    ext i j
    by_cases hj : j.val < l
    · simp [hj, freeColumns]
    · simp [hj]
  rw [replaceColumns, h, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one]

/-- In the basis given by U, exchange the first l columns with the independent matrix. -/
private def ts_sh_swap {k m l : ℕ} (hl : l ≤ k) (U : Ortho k) :
    (Mat k m × Mat l m) →ₗ[ℝ] (Mat k m × Mat l m) where
  toFun := fun p ↦ (replaceColumns p.1 U p.2, freeColumns hl p.1 U)
  map_add' := by
    intro p q
    apply Prod.ext
    · change replaceColumns (p.1 + q.1) U (p.2 + q.2) =
        replaceColumns p.1 U p.2 + replaceColumns q.1 U q.2
      unfold replaceColumns
      rw [← Matrix.add_mul]
      congr 1
      ext i j
      by_cases hj : j.val < l <;> simp [hj, Matrix.add_mul]
    · ext i j
      simp [freeColumns, Matrix.add_mul]
  map_smul' := by
    intro a p
    apply Prod.ext
    · change replaceColumns (a • p.1) U (a • p.2) = a • replaceColumns p.1 U p.2
      unfold replaceColumns
      rw [← Matrix.smul_mul]
      congr 1
      ext i j
      by_cases hj : j.val < l <;> simp [hj]
    · ext i j
      simp [freeColumns]

private theorem ts_sh_swap_swap {k m l : ℕ} (hl : l ≤ k) (U : Ortho k) (p : Mat k m × Mat l m) :
    ts_sh_swap hl U (ts_sh_swap hl U p) = p :=
  Prod.ext (ts_sh_replace_twice hl p.1 U p.2) (freeColumns_replaceColumns hl p.1 U p.2)

/-- A linear involution preserves every additive Haar measure. -/
private theorem ts_sh_involution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (μ : Measure V)
    [Measure.IsAddHaarMeasure μ] (T : V →ₗ[ℝ] V) (h : ∀ x, T (T x) = x) :
    MeasurePreserving T μ μ := by
  have hdet : LinearMap.det T * LinearMap.det T = 1 := by
    rw [← LinearMap.det_comp, show T ∘ₗ T = LinearMap.id from LinearMap.ext h, LinearMap.det_id]
  have hne : LinearMap.det T ≠ 0 := fun h => by simp [h] at hdet
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hne]
  have habs : |(LinearMap.det T)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h | h <;> simp [h]
  rw [habs, ENNReal.ofReal_one, one_smul]

private theorem ts_sh_swap_preserving {k m l : ℕ} (hl : l ≤ k) (U : Ortho k) :
    MeasurePreserving (ts_sh_swap (m := m) hl U)
      ((matrixVolume k m).prod (matrixVolume l m)) ((matrixVolume k m).prod (matrixVolume l m)) := by
  have : BorelSpace (Mat k m × Mat l m) := Prod.borelSpace
  have h : ((matrixVolume k m).prod (matrixVolume l m)).IsAddHaarMeasure := inferInstance
  exact @ts_sh_involution (Mat k m × Mat l m) _ _ _ this _
    ((matrixVolume k m).prod (matrixVolume l m)) h _ (ts_sh_swap_swap hl U)

private theorem ts_sh_entry_mul {k m : ℕ} {B : ℝ} (hB : 0 ≤ B) {A : Mat k m}
    (hA : A ∈ matBox k m B) (V : Matrix (Fin k) (Fin k) ℝ) (hV : ∀ i j, |V i j| ≤ 1) :
    A * V ∈ matBox k m (k * B) := by
  intro i j
  rw [Matrix.mul_apply]
  calc |∑ a, A i a * V a j| ≤ ∑ a, |A i a * V a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin k, B := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact (mul_le_mul (hA i a) (hV a j) (abs_nonneg _) hB).trans_eq (mul_one B)
    _ = k * B := by simp

private theorem ts_sh_ortho_entry {k : ℕ} (U : Ortho k) (i j : Fin k) : |U.val i j| ≤ 1 :=
  entry_norm_bound_of_unitary U.2 i j

/-! ### The shear in frequency -/

/-- The frequency in the free coordinates that corresponds to an output frequency. -/
private def ts_sh_freq {m q : ℕ} (ξ : E m) (F : Mat q m) : E q :=
  WithLp.toLp 2 fun b => -∑ a, F a b * ξ a

private theorem ts_sh_continuous_freq (m q : ℕ) :
    Continuous (fun p : E m × Mat q m => ts_sh_freq p.1 p.2) := by
  unfold ts_sh_freq
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b => ?_)
  refine (continuous_finsetSum _ fun a _ => ?_).neg
  exact (continuous_snd.matrix_elem a b).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst)

private theorem ts_sh_inner_glue {m q : ℕ} (x y : Z q m) :
    inner ℝ (glueMK m q x) (glueMK m q y) = inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := by
  change inner ℝ (WithLp.toLp 2 (Fin.append (fun i ↦ x.2 i) (fun i ↦ x.1 i)) : E (m+q))
    (WithLp.toLp 2 (Fin.append (fun i ↦ y.2 i) (fun i ↦ y.1 i))) = _
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact add_comm _ _

private theorem ts_sh_norm_glue {m q : ℕ} (x : Z q m) :
    ‖glueMK m q x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, ts_sh_inner_glue]

private theorem ts_sh_inner_PA {m q : ℕ} (F : Mat q m) (x : Z q m) (ξ : E m) :
    inner ℝ (PA F x) ξ = inner ℝ x.1 (ts_sh_freq ξ F) + inner ℝ x.2 ξ := by
  have h : inner ℝ (Matrix.toEuclideanLin F x.1) ξ = -inner ℝ x.1 (ts_sh_freq ξ F) := by
    simp only [PiLp.inner_apply, ts_sh_freq, RCLike.inner_apply, conj_trivial, neg_mul,
      Finset.sum_neg_distrib, neg_neg, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [PA, inner_sub_left, h]
  ring

private theorem ts_sh_magnitude {m q : ℕ} (τ : Measure (Z q m)) (F : Mat q m) (ξ : E m) :
    magnitude (τ.map (PA F)) ξ =
      magnitude (τ.map (glueMK m q)) (glueMK m q (ts_sh_freq ξ F, ξ)) := by
  have hPA : Measurable (PA F) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  unfold magnitude
  rw [charFun_apply, charFun_apply, integral_map hPA.aemeasurable (by fun_prop),
    integral_map (glueMK m q).continuous.measurable.aemeasurable (by fun_prop)]
  simp only [real_inner_smul_right, ts_sh_inner_glue, ts_sh_inner_PA]

private theorem ts_sh_norm_freq {m q : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : E m) {F : Mat q m}
    (hF : F ∈ matBox q m D) : ‖ts_sh_freq ξ F‖ ≤ (q+1) * (m * D) * ‖ξ‖ := by
  have hb (b : Fin q) : ‖ts_sh_freq ξ F b‖ ≤ (m * D) * ‖ξ‖ := by
    change ‖-∑ a, F a b * ξ a‖ ≤ _
    rw [norm_neg]
    calc _ ≤ ∑ a, ‖F a b * ξ a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin m, D * ‖ξ‖ := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          exact mul_le_mul (hF a b) (PiLp.norm_apply_le ξ a) (norm_nonneg _) hD
      _ = _ := by simp; ring
  have h0 : 0 ≤ (m * D) * ‖ξ‖ := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc _ ≤ ∑ _b : Fin q, ((m * D) * ‖ξ‖)^2 := Finset.sum_le_sum fun b _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hb b) 2
    _ = q * ((m * D) * ‖ξ‖)^2 := by simp
    _ ≤ (q+1)^2 * ((m * D) * ‖ξ‖)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    _ = _ := by ring

/-- A translation of the matrix moves the frequency by a multiple of the given vector. -/
private def ts_sh_shift {m q : ℕ} (ξ : E m) (r : E q) : Mat q m :=
  Matrix.of fun a b => -(ξ a / ‖ξ‖ * r b)

private theorem ts_sh_freq_shift {m q : ℕ} {ξ : E m} (hξ : ξ ≠ 0) (F : Mat q m) (r : E q) :
    ts_sh_freq ξ (F + ts_sh_shift ξ r) = ts_sh_freq ξ F + ‖ξ‖ • r := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  ext b
  change -∑ a, (F a b + -(ξ a / ‖ξ‖ * r b)) * ξ a = -∑ a, F a b * ξ a + ‖ξ‖ * r b
  have h : ∑ a, (ξ a)^2 = ‖ξ‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ => (sq_abs _).symm
  have h2 : ∑ a, (F a b + -(ξ a / ‖ξ‖ * r b)) * ξ a =
      ∑ a, F a b * ξ a - (∑ a, (ξ a)^2) * (r b / ‖ξ‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h2, h]
  field_simp
  ring

private theorem ts_sh_shift_box {m q : ℕ} {B : ℝ} (ξ : E m) {r : E q}
    (hr : r ∈ Metric.closedBall (0 : E q) B) {F : Mat q m}
    (hF : F + ts_sh_shift ξ r ∈ matBox q m B) : F ∈ matBox q m (2*B) := by
  intro a b
  have h1 : |F a b + -(ξ a / ‖ξ‖ * r b)| ≤ B := hF a b
  have h2 : |ξ a / ‖ξ‖ * r b| ≤ B := by
    rw [abs_mul, abs_div, abs_norm]
    have hu : |ξ a| / ‖ξ‖ ≤ 1 := div_le_one_of_le₀ (PiLp.norm_apply_le ξ a) (norm_nonneg _)
    have hrb : |r b| ≤ B := (PiLp.norm_apply_le r b).trans (mem_closedBall_zero_iff.mp hr)
    exact (mul_le_mul hu hrb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  calc |F a b| = |(F a b + -(ξ a / ‖ξ‖ * r b)) + ξ a / ‖ξ‖ * r b| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

private theorem ts_sh_scale {q : ℕ} {t : ℝ} (ht : 0 < t) (c : E q) {G : E q → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ r, G (c + t • r) = ENNReal.ofReal ((t^q)⁻¹) * ∫⁻ η, G η := by
  have h := lintegral_map (μ := (volume : Measure (E q))) (f := fun η => G (c + η))
    (hG.comp (measurable_const_add c)) (measurable_const_smul t)
  rw [Measure.map_addHaar_smul _ ht.ne', lintegral_smul_measure, lintegral_add_left_eq_self] at h
  rw [← h, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  rfl

/-- At a fixed frequency, the average over the matrices is an average over a ball. -/
private theorem ts_sh_fixed {m q : ℕ} {B : ℝ} (hB : 0 < B) {ξ : E m} (hξ : ξ ≠ 0)
    {G : E q → ℝ≥0∞} (hG : Measurable G) :
    volume (Metric.closedBall (0 : E q) B) * ∫⁻ F, G (ts_sh_freq ξ F) ∂matrixLaw q m B ≤
      matrixVolume q m (matBox q m (2*B)) * (ENNReal.ofReal ((‖ξ‖^q)⁻¹) *
        ∫⁻ η in Metric.closedBall 0 (((q+1) * (m * (2*B)) + B) * ‖ξ‖), G η) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hw : Measurable (fun F : Mat q m => ts_sh_freq ξ F) :=
    ((ts_sh_continuous_freq m q).comp (continuous_const.prodMk continuous_id)).measurable
  let R := Metric.closedBall (0 : E q) (((q+1) * (m * (2*B)) + B) * ‖ξ‖)
  have hR : MeasurableSet R := Metric.isClosed_closedBall.measurableSet
  have hbox (D : ℝ) := measurableSet_matBox q m D
  -- translate the matrix by the shift with parameter r
  have hshift (r : E q) (hr : r ∈ Metric.closedBall (0 : E q) B) :
      ∫⁻ F, G (ts_sh_freq ξ F) ∂matrixLaw q m B ≤
        ∫⁻ F in matBox q m (2*B), G (ts_sh_freq ξ F + ‖ξ‖ • r) ∂matrixVolume q m := by
    rw [matrixLaw, ← lintegral_indicator (hbox _), ← lintegral_indicator (hbox _),
      ← lintegral_add_right_eq_self _ (ts_sh_shift ξ r)]
    refine lintegral_mono fun F => ?_
    by_cases hF : F + ts_sh_shift ξ r ∈ matBox q m B
    · rw [indicator_of_mem hF, indicator_of_mem (ts_sh_shift_box ξ hr hF),
        ts_sh_freq_shift hξ]
    · rw [indicator_of_notMem hF]
      exact zero_le
  have hinner (F : Mat q m) (hF : F ∈ matBox q m (2*B)) :
      ∫⁻ r in Metric.closedBall (0 : E q) B, G (ts_sh_freq ξ F + ‖ξ‖ • r) ≤
        ENNReal.ofReal ((‖ξ‖^q)⁻¹) * ∫⁻ η in R, G η := by
    rw [← lintegral_indicator hR, ← ts_sh_scale hn (ts_sh_freq ξ F) (hG.indicator hR),
      ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Metric.closedBall (0 : E q) B
    · have hmem : ts_sh_freq ξ F + ‖ξ‖ • r ∈ R := by
        rw [mem_closedBall_zero_iff] at hr ⊢
        refine (norm_add_le _ _).trans ?_
        rw [add_mul, norm_smul, norm_norm, mul_comm B]
        exact add_le_add (ts_sh_norm_freq (by positivity) ξ hF)
          (mul_le_mul_of_nonneg_left hr hn.le)
      rw [indicator_of_mem hr, indicator_of_mem hmem]
    · rw [indicator_of_notMem hr]
      exact zero_le
  calc _ = ∫⁻ _r in Metric.closedBall (0 : E q) B,
          ∫⁻ F, G (ts_sh_freq ξ F) ∂matrixLaw q m B := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ r in Metric.closedBall (0 : E q) B, (∫⁻ F in matBox q m (2*B),
          G (ts_sh_freq ξ F + ‖ξ‖ • r) ∂matrixVolume q m) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hshift
    _ = ∫⁻ F in matBox q m (2*B), (∫⁻ r in Metric.closedBall (0 : E q) B,
          G (ts_sh_freq ξ F + ‖ξ‖ • r)) ∂matrixVolume q m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact hG.comp ((hw.comp measurable_snd).add (measurable_fst.const_smul ‖ξ‖))
    _ ≤ ∫⁻ _F in matBox q m (2*B), (ENNReal.ofReal ((‖ξ‖^q)⁻¹) * ∫⁻ η in R, G η)
          ∂matrixVolume q m := setLIntegral_mono' (hbox _) hinner
    _ = _ := by rw [setLIntegral_const, mul_comm]

private theorem ts_sh_shell_measurable (m i : ℕ) : MeasurableSet (shell m i) :=
  (measurableSet_le measurable_id.norm measurable_const).inter
    ((MeasurableSet.const _).union (measurableSet_lt measurable_const measurable_id.norm))

private theorem ts_sh_disjoint_shells (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (shell m i) (shell m j) := by
  have hlt {i j : ℕ} (h : i < j) : Disjoint (shell m i) (shell m j) := by
    refine Set.disjoint_left.mpr fun ξ hi hj => ?_
    have hpow : (2 : ℝ) ^ i ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hi.1.trans hpow)) (hj.2.resolve_left (by omega))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Gluing the blocks changes Lebesgue measure by a finite constant only. -/
private theorem ts_sh_glue_volume (m q : ℕ) : ∃ c : ℝ≥0, ∀ g : E (m+q) → ℝ≥0∞, Measurable g →
    ∫⁻ p : E q × E m, g (glueMK m q p) = c * ∫⁻ ζ, g ζ := by
  have hprod : (volume : Measure (E q × E m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h : ((volume : Measure (E q × E m)).map (glueMK m q)).IsAddHaarMeasure :=
    (glueMK m q).isAddHaarMeasure_map volume
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure (E q × E m)).map (glueMK m q)) volume,
    fun g hg => ?_⟩
  have heq := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (E q × E m)).map (glueMK m q)) volume
  rw [← lintegral_map hg (glueMK m q).continuous.measurable]
  exact (congrArg (fun ν => ∫⁻ ζ, g ζ ∂ν) heq).trans (lintegral_smul_measure _ _)

/-- A dyadic window that starts at i and has a fixed length lies in the shells from i on. -/
private theorem ts_sh_window {n i L : ℕ} (hi : 1 ≤ i) {ζ : E n} (hlow : (2:ℝ)^(i-1) < ‖ζ‖)
    (hup : ‖ζ‖ ≤ (2:ℝ)^(i+L)) : ζ ∈ ⋃ l ∈ Finset.range (L+1), shell n (i+l) := by
  classical
  have hex : ∃ l : ℕ, ‖ζ‖ ≤ (2:ℝ)^(i+l) := ⟨L, hup⟩
  simp only [mem_iUnion]
  refine ⟨Nat.find hex, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hup)),
    Nat.find_spec hex, Or.inr ?_⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]; exact hlow
  · have h := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
    rw [not_le] at h
    rwa [show i + Nat.find hex - 1 = i + (Nat.find hex - 1) by omega]

/-- Averaging the output over the free columns gains q powers of the side, on every annulus i ≥ 1.
The bound uses a fixed number of neighbouring annuli of the quotient measure. -/
theorem shear_average (m q : ℕ) (hm : 1 ≤ m) (B : ℝ) (hB : 0 < B) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∀ (τ : Measure (Z q m)) [IsFiniteMeasure τ], ∀ i : ℕ, 1 ≤ i →
      ∫⁻ F, freqSquare (τ.map (PA F)) i ∂matrixLaw q m B ≤
        ENNReal.ofReal (C*side i^(q:ℝ)) *
          ∑ l ∈ Finset.range (L+1), freqSquare (τ.map (glueMK m q)) (i+l) := by
  let C₁ : ℝ := (q+1) * (m * (2*B)) + B
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (C₁+1) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨c, hc⟩ := ts_sh_glue_volume m q
  let v := volume (Metric.closedBall (0 : E q) B)
  have hv0 : v ≠ 0 := (Metric.measure_closedBall_pos volume 0 hB).ne'
  have hvt : v ≠ ∞ := measure_closedBall_lt_top.ne
  let w := matrixVolume q m (matBox q m (2*B))
  have hwt : w ≠ ∞ := (matrixVolume_matBox_lt_top q m (2*B)).ne
  let K : ℝ≥0∞ := v⁻¹ * w * c
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv0) hwt)
    ENNReal.coe_ne_top
  refine ⟨(K.toReal+1) * 2^q, L, by positivity, fun τ _ i hi => ?_⟩
  let ρ := τ.map (glueMK m q)
  have hρ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (τ.map (glueMK m q)))
  let g : E (m+q) → ℝ≥0∞ := fun ζ => magnitude ρ ζ ^ 2
  have hg : Measurable g := by
    have hchar : Continuous (charFun ρ) := continuous_charFun
    exact ((hchar.comp (continuous_const_smul _)).norm.measurable.ennreal_ofReal).pow_const 2
  let U := ⋃ l ∈ Finset.range (L+1), shell (m+q) (i+l)
  have hU : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun l _ => ts_sh_shell_measurable _ _
  have hfin : IsFiniteMeasure (matrixLaw q m B) := matrixLaw_isFinite q m B
  have hside : 0 < side i := side_pos i
  have hglue : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
  -- the estimate at a fixed frequency in the shell
  have hfix (ξ : E m) (hξ : ξ ∈ shell m i) :
      ∫⁻ F, g (glueMK m q (ts_sh_freq ξ F, ξ)) ∂matrixLaw q m B ≤
        v⁻¹ * w * ENNReal.ofReal (2^q * side i^q) *
          ∫⁻ η, U.indicator g (glueMK m q (η, ξ)) := by
    have hlow : (2:ℝ)^(i-1) < ‖ξ‖ := hξ.2.resolve_left (by omega)
    have hn : 0 < ‖ξ‖ := lt_trans (by positivity) hlow
    have hne : ξ ≠ 0 := norm_pos_iff.mp hn
    have hpow : (2:ℝ)^i = 2 * 2^(i-1) := by
      rw [← pow_succ']; congr 1; omega
    have hsi : side i * 2^i = 1 := by
      rw [side, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hinv : (‖ξ‖^q)⁻¹ ≤ 2^q * side i^q := by
      rw [← mul_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ q
      rw [inv_le_iff_one_le_mul₀ hn]
      calc (1:ℝ) = 2 * side i * 2^(i-1) := by rw [← hsi, hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow.le (by positivity)
    have hGm : Measurable (fun η : E q => g (glueMK m q (η, ξ))) :=
      hg.comp (hglue.comp (measurable_id.prodMk measurable_const))
    have hmono : ∫⁻ η in Metric.closedBall 0 (C₁ * ‖ξ‖), g (glueMK m q (η, ξ)) ≤
        ∫⁻ η, U.indicator g (glueMK m q (η, ξ)) := by
      rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun η => ?_
      by_cases hη : η ∈ Metric.closedBall (0 : E q) (C₁ * ‖ξ‖)
      · have hsq := ts_sh_norm_glue (m := m) (q := q) (η, ξ)
        dsimp only at hsq
        rw [mem_closedBall_zero_iff] at hη
        have h1 : ‖ξ‖ ≤ ‖glueMK m q (η, ξ)‖ :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖η‖]) (norm_nonneg _)
        have h2 : ‖glueMK m q (η, ξ)‖ ≤ ‖η‖ + ‖ξ‖ :=
          le_of_sq_le_sq (by nlinarith [norm_nonneg η, norm_nonneg ξ]) (by positivity)
        have hmem : glueMK m q (η, ξ) ∈ U := by
          refine ts_sh_window hi (hlow.trans_le h1) (h2.trans ?_)
          calc ‖η‖ + ‖ξ‖ ≤ (C₁+1) * ‖ξ‖ := by linarith
            _ ≤ 2^L * 2^i := mul_le_mul hL.le hξ.1 (norm_nonneg _) (by positivity)
            _ = _ := by rw [pow_add, mul_comm]
        rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hη), indicator_of_mem hmem]
      · rw [indicator_of_notMem hη]
        exact zero_le
    have h := ts_sh_fixed hB hne hGm
    calc _ = v⁻¹ * (v * ∫⁻ F, g (glueMK m q (ts_sh_freq ξ F, ξ)) ∂matrixLaw q m B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
      _ ≤ v⁻¹ * (w * (ENNReal.ofReal (2^q * side i^q) *
            ∫⁻ η, U.indicator g (glueMK m q (η, ξ)))) := by
          refine mul_le_mul_right (h.trans ?_) _
          exact mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) hmono) _
      _ = _ := by simp only [mul_assoc]
  have hmeas : Measurable (fun p : Mat q m × E m =>
      g (glueMK m q (ts_sh_freq p.2 p.1, p.2))) :=
    hg.comp (hglue.comp (((ts_sh_continuous_freq m q).measurable.comp measurable_swap).prodMk
      measurable_snd))
  have hUg : Measurable (fun p : E q × E m => U.indicator g (glueMK m q p)) :=
    (hg.indicator hU).comp hglue
  calc ∫⁻ F, freqSquare (τ.map (PA F)) i ∂matrixLaw q m B
      = ∫⁻ F, (∫⁻ ξ in shell m i, g (glueMK m q (ts_sh_freq ξ F, ξ))) ∂matrixLaw q m B := by
        simp only [freqSquare, ts_sh_magnitude, g, ρ]
    _ = ∫⁻ ξ in shell m i, (∫⁻ F, g (glueMK m q (ts_sh_freq ξ F, ξ)) ∂matrixLaw q m B) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ ξ in shell m i, v⁻¹ * w * ENNReal.ofReal (2^q * side i^q) *
          ∫⁻ η, U.indicator g (glueMK m q (η, ξ)) :=
        setLIntegral_mono' (ts_sh_shell_measurable m i) hfix
    _ ≤ ∫⁻ ξ, v⁻¹ * w * ENNReal.ofReal (2^q * side i^q) *
          ∫⁻ η, U.indicator g (glueMK m q (η, ξ)) := setLIntegral_le_lintegral _ _
    _ = v⁻¹ * w * ENNReal.ofReal (2^q * side i^q) *
          ∫⁻ p : E q × E m, U.indicator g (glueMK m q p) := by
        rw [lintegral_const_mul _ hUg.lintegral_prod_left', Measure.volume_eq_prod,
          lintegral_prod_symm _ hUg.aemeasurable]
    _ = K * ENNReal.ofReal (2^q * side i^q) * ∫⁻ ζ in U, g ζ := by
        rw [hc _ (hg.indicator hU), lintegral_indicator hU]
        ring
    _ ≤ ENNReal.ofReal ((K.toReal+1) * 2^q * side i^(q:ℝ)) * ∫⁻ ζ in U, g ζ := by
        refine mul_le_mul_left ?_ _
        rw [Real.rpow_natCast, mul_assoc (K.toReal+1),
          ENNReal.ofReal_mul (p := K.toReal+1) (by positivity)]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_toReal hK, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        rw [lintegral_biUnion_finset (fun a _ b _ hab => ts_sh_disjoint_shells (m+q)
          (fun h => hab (Nat.add_left_cancel h))) (fun l _ => ts_sh_shell_measurable _ _)]
        rfl

/-- Up to a constant and a larger box, integrals over matrices are bounded by integrals in which
the first columns in a fixed frame are drawn again independently. -/
theorem replace_integral_le (k m l : ℕ) (hl : l ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ (C B' : ℝ), 0 < C ∧ 0 < B' ∧ ∀ (U : Ortho k) (f : Mat k m → ℝ≥0∞), Measurable f →
      ∫⁻ A, f A ∂matrixLaw k m B ≤ ENNReal.ofReal C *
        ∫⁻ A, ∫⁻ F, f (replaceColumns A U F) ∂matrixLaw l m B' ∂matrixLaw k m B' := by
  let v := matrixVolume l m (matBox l m B)
  have hv0 : 0 < v := ts_sh_box_pos l m hB
  have hvt : v < ∞ := matrixVolume_matBox_lt_top l m B
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0.ne' hvt.ne
  refine ⟨v.toReal⁻¹, (k+1)^2*B, by positivity, by positivity, fun U f hf => ?_⟩
  set B' : ℝ := (k+1)^2*B with hB'
  let μ := (matrixVolume k m).prod (matrixVolume l m)
  let T := ts_sh_swap (m := m) hl U
  have hT : MeasurePreserving T μ μ := ts_sh_swap_preserving hl U
  let S := matBox k m B' ×ˢ matBox l m B'
  have hS : MeasurableSet S := (measurableSet_matBox k m B').prod (measurableSet_matBox l m B')
  have hf1 : Measurable (fun p : Mat k m × Mat l m => f p.1) := hf.comp measurable_fst
  have hright : ∫⁻ A, ∫⁻ F, f (replaceColumns A U F) ∂matrixLaw l m B' ∂matrixLaw k m B' =
      ∫⁻ p in T ⁻¹' S, f p.1 ∂μ := by
    have h1 := hT.setLIntegral_comp_preimage (hT.measurable hS) hf1
    have h2 : T ⁻¹' (T ⁻¹' S) = S := by
      ext p
      change T (T p) ∈ S ↔ p ∈ S
      rw [show T (T p) = p from ts_sh_swap_swap hl U p]
    rw [h2] at h1
    rw [← h1, ← Measure.prod_restrict]
    exact (lintegral_prod (fun p : Mat k m × Mat l m => f (T p).1)
      (hf1.comp hT.measurable).aemeasurable).symm
  have hkB : (k:ℝ) * B ≤ B' := by
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [hB']
    exact mul_le_mul_of_nonneg_right (by nlinarith) hB.le
  have hsub : matBox k m B ×ˢ matBox l m B ⊆ T ⁻¹' S := by
    rintro ⟨A, F⟩ ⟨hA, hF⟩
    have hAU := ts_sh_entry_mul hB.le hA U.val (ts_sh_ortho_entry U)
    refine ⟨?_, fun i j => (hAU i _).trans hkB⟩
    have hk1 : (0:ℝ) ≤ (k+1)*B := by positivity
    have hin : (Matrix.of fun i (j : Fin k) => if hj : j.val < l then F i ⟨j.val,hj⟩
        else (A * U.val) i j) ∈ matBox k m ((k+1)*B) := by
      intro i j
      rw [Matrix.of_apply]
      split_ifs with hj
      · refine (hF i _).trans ?_
        nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      · refine (hAU i j).trans ?_
        nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h := ts_sh_entry_mul hk1 hin (star U.val) (fun i j => by
      rw [Matrix.star_apply]; simpa using ts_sh_ortho_entry U j i)
    intro i j
    refine (h i j).trans ?_
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [hB', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hB.le
  have hleft : v * ∫⁻ A, f A ∂matrixLaw k m B ≤ ∫⁻ p in T ⁻¹' S, f p.1 ∂μ := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    rw [← Measure.prod_restrict, lintegral_prod _ hf1.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hf, mul_comm]
    rfl
  rw [hright, ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_toReal hvt.ne]
  calc _ = v⁻¹ * (v * ∫⁻ A, f A ∂matrixLaw k m B) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hv0.ne' hvt.ne, one_mul]
    _ ≤ _ := by gcongr

end NullSections
