-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ColumnChart
public import NullSections.Kernel
public import NullSections.Borel
public import NullSections.Joint
public import NullSections.MatrixSplit
public import NullSections.Restoration

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma lp_side_eq_zpow (n : ℕ) : side n = (2 : ℝ) ^ (-(n : ℤ)) := by
  rfl

private lemma lp_tendsto_const_mul_side {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n => C * side n) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => mul_pos hC (side_pos n)⟩
  have hs : Tendsto side atTop (𝓝 (0 : ℝ)) := by
    have hfun : side = fun n : ℕ => ((2 : ℝ)⁻¹) ^ n := by
      funext n
      rw [lp_side_eq_zpow, zpow_neg, zpow_natCast, inv_pow]
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := C)).mul hs

private lemma lp_mem_spatialCube_self {k m : ℕ} (n : ℕ) (x : Z k m) :
    x ∈ spatialCube n (spatialCell n x) := by
  exact rfl

private lemma lp_PA_sub {l m : ℕ} (A : Mat l m) (x' x : Z l m) :
    PA A x' - PA A x = (x'.2 - x.2) - Matrix.toEuclideanLin A (x'.1 - x.1) := by
  change (x'.2 - Matrix.toEuclideanLin A x'.1) - (x.2 - Matrix.toEuclideanLin A x.1) = _
  rw [map_sub]
  abel

private lemma lp_starProjection_orth_eq_zero {n : ℕ} (W : Submodule ℝ (E n)) {v : E n}
    (hv : v ∈ W) : Wᗮ.starProjection v = 0 := by
  have hmem : Wᗮ.starProjection v ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ v
  have horth : v - Wᗮ.starProjection v ∈ Wᗮᗮ := by
    simp
  have h1 : inner ℝ (Wᗮ.starProjection v) (v - Wᗮ.starProjection v) = 0 := by
    rw [Submodule.mem_orthogonal] at horth
    exact horth (Wᗮ.starProjection v) hmem
  have h2 : inner ℝ (Wᗮ.starProjection v) v = 0 := by
    rw [Submodule.mem_orthogonal] at hmem
    exact (real_inner_comm _ _).trans (hmem v hv)
  have h3 : inner ℝ (Wᗮ.starProjection v) (Wᗮ.starProjection v) = 0 := by
    rw [inner_sub_right, h2, zero_sub, neg_eq_zero] at h1
    exact h1
  exact inner_self_eq_zero.mp h3

private lemma lp_norm_starProjection_le {n : ℕ} (K : Submodule ℝ (E n)) (v : E n) :
    ‖K.starProjection v‖ ≤ ‖v‖ := by
  have hmem : K.starProjection v ∈ K := Submodule.starProjection_apply_mem K v
  have horth : v - K.starProjection v ∈ Kᗮ := by
    simp
  have h1 : inner ℝ (K.starProjection v) (v - K.starProjection v) = 0 := by
    rw [Submodule.mem_orthogonal] at horth
    exact horth (K.starProjection v) hmem
  have hsq : ‖K.starProjection v‖ ^ 2 = inner ℝ (K.starProjection v) v := by
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_sub_right] at h1
    linarith
  have hle : ‖K.starProjection v‖ ^ 2 ≤ ‖K.starProjection v‖ * ‖v‖ := by
    rw [hsq]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖K.starProjection v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖K.starProjection v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma lp_single_ofLp {l : ℕ} (i j : Fin l) :
    (EuclideanSpace.single i (1 : ℝ)).ofLp j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl]
    simp [EuclideanSpace.single]
  · rw [ite_eq_right h]
    simp [EuclideanSpace.single, h]

private lemma lp_norm_sub_last_coord {l : ℕ} (hl : 1 ≤ l) (U : Ortho l) (y : E l) :
    let hl1 : l - 1 ≤ l := Nat.sub_le l 1
    let u := orthIso U (EuclideanSpace.single ⟨l - 1, by omega⟩ (1 : ℝ))
    let t := (orthIso U).symm y ⟨l - 1, by omega⟩
    ‖y - t • u‖ = ‖coords hl1 U y‖ := by
  intro hl1 u t
  let idx : Fin l := ⟨l - 1, by omega⟩
  let c : E l := (orthIso U).symm y
  let c_trunc : E l := WithLp.toLp 2 fun j : Fin l => if j.val < l - 1 then c.ofLp j else 0
  have hdecomp : (orthIso U).symm (y - t • u) = c_trunc := by
    have h1 : (orthIso U).symm (y - t • u) =
        c - t • EuclideanSpace.single idx (1 : ℝ) := by
      simp [c, u, idx, map_sub, map_smul]
    rw [h1]
    ext j
    have hsub : (c - t • EuclideanSpace.single idx (1 : ℝ)).ofLp j =
        c.ofLp j - t * (EuclideanSpace.single idx (1 : ℝ)).ofLp j := by simp
    change (c - t • EuclideanSpace.single idx (1 : ℝ)).ofLp j = c_trunc.ofLp j
    rw [hsub, lp_single_ofLp]
    by_cases hj : j.val < l - 1
    · have hne : j ≠ idx := fun h => by
        have hv : j.val = l - 1 := congrArg Fin.val h
        omega
      simp [c_trunc, hj, hne]
    · have heq : j = idx := Fin.ext (by change j.val = l - 1; have := j.isLt; omega)
      rw [heq]
      simp [c_trunc, idx, t, c]
  rw [← (orthIso U).symm.norm_map (y - t • u), hdecomp]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let e : Fin ((l - 1) + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel hl)
  rw [← Fintype.sum_equiv e (fun j => ‖c_trunc.ofLp (e j)‖ ^ 2) (fun j => ‖c_trunc.ofLp j‖ ^ 2)
    (fun _ => rfl)]
  rw [Fin.sum_univ_castSucc]
  have hlast : c_trunc.ofLp (e (Fin.last (l - 1))) = 0 := by
    have hval : (e (Fin.last (l - 1))).val = l - 1 := by simp [e]
    simp [c_trunc, hval]
  rw [hlast, norm_zero, zero_pow two_ne_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : (e i.castSucc).val < l - 1 := by simp [e]
  have heq : e i.castSucc = Fin.castLE hl1 i := Fin.ext (by simp [e])
  simp [c_trunc, coords, c, hlt, heq]

private lemma lp_mul_eq_last_add_freeColumns {l m : ℕ} (hl : 1 ≤ l) (A : Mat l m)
    (U : Ortho l) (y : E l) :
    let hl1 : l - 1 ≤ l := Nat.sub_le l 1
    let u := orthIso U (EuclideanSpace.single ⟨l - 1, by omega⟩ (1 : ℝ))
    let t := (orthIso U).symm y ⟨l - 1, by omega⟩
    Matrix.toEuclideanLin A y =
      t • Matrix.toEuclideanLin A u +
        Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U y) := by
  intro hl1 u t
  let idx : Fin l := ⟨l - 1, by omega⟩
  let c : E l := (orthIso U).symm y
  let c_trunc : E l := WithLp.toLp 2 fun j : Fin l => if j.val < l - 1 then c.ofLp j else 0
  have hrot : ∀ z : E l, Matrix.toEuclideanLin A z =
      Matrix.toEuclideanLin (A * U.val) ((orthIso U).symm z) := by
    intro z
    have hz : Matrix.toEuclideanLin U.val ((orthIso U).symm z) = z :=
      (orthIso U).apply_symm_apply z
    have hmul := Matrix.toLpLin_mul_same (p := 2) A U.val
    have hfun := LinearMap.congr_fun hmul ((orthIso U).symm z)
    simpa [LinearMap.comp_apply, hz] using hfun.symm
  have hc_eq : c = t • EuclideanSpace.single idx (1 : ℝ) + c_trunc := by
    ext j
    have hadd : (t • EuclideanSpace.single idx (1 : ℝ) + c_trunc).ofLp j =
        t * (EuclideanSpace.single idx (1 : ℝ)).ofLp j + c_trunc.ofLp j := by simp
    change c.ofLp j = (t • EuclideanSpace.single idx (1 : ℝ) + c_trunc).ofLp j
    rw [hadd, lp_single_ofLp]
    by_cases hj : j.val < l - 1
    · have hne : j ≠ idx := fun h => by
        have hv : j.val = l - 1 := congrArg Fin.val h
        omega
      simp [c_trunc, hj, hne]
    · have heq : j = idx := Fin.ext (by change j.val = l - 1; have := j.isLt; omega)
      rw [heq]
      simp [c_trunc, idx, t, c]
  have htrunc : Matrix.toEuclideanLin (A * U.val) c_trunc =
      Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U y) := by
    ext i
    change ∑ j : Fin l, (A * U.val) i j * c_trunc.ofLp j =
      ∑ j' : Fin (l - 1), (freeColumns hl1 A U) i j' * (coords hl1 U y).ofLp j'
    let e : Fin ((l - 1) + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel hl)
    rw [← Fintype.sum_equiv e (fun j => (A * U.val) i (e j) * c_trunc.ofLp (e j))
      (fun j => (A * U.val) i j * c_trunc.ofLp j) (fun _ => rfl)]
    rw [Fin.sum_univ_castSucc]
    have hlast : c_trunc.ofLp (e (Fin.last (l - 1))) = 0 := by
      have hval : (e (Fin.last (l - 1))).val = l - 1 := by simp [e]
      simp [c_trunc, hval]
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hlt : (e j'.castSucc).val < l - 1 := by simp [e]
    have heq : e j'.castSucc = Fin.castLE hl1 j' := Fin.ext (by simp [e])
    simp [c_trunc, freeColumns, coords, c, hlt, heq]
  rw [hrot y, hrot u]
  have hu_symm : (orthIso U).symm u = EuclideanSpace.single idx (1 : ℝ) := by
    simp [u, idx]
  rw [hu_symm]
  change Matrix.toEuclideanLin (A * U.val) c = _
  rw [hc_eq, map_add, map_smul, htrunc]

private lemma lp_norm_glueMK_le {l m : ℕ} (x : Z l m) :
    ‖glueMK m l x‖ ≤ 2 * ‖x‖ := by
  have hsq : ‖glueMK m l x‖ ^ 2 = ‖x.2‖ ^ 2 + ‖x.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin (m + l), ‖Fin.append (fun j => x.2.ofLp j) (fun j => x.1.ofLp j) i‖ ^ 2) = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]
  have h1 : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hle : ‖glueMK m l x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    nlinarith [norm_nonneg x.1, norm_nonneg x.2, norm_nonneg x]
  nlinarith [norm_nonneg (glueMK m l x), norm_nonneg x]

private lemma lp_starProjection_dist_le_proj {l m : ℕ} (hl : 1 ≤ l) (A : Mat l m) (U : Ortho l)
    (x' x : Z l m) :
    dist ((graphLine hl A U)ᗮ.starProjection (glueMK m l x'))
         ((graphLine hl A U)ᗮ.starProjection (glueMK m l x)) ≤
      2 * dist (proj (Nat.sub_le l 1) A U x') (proj (Nat.sub_le l 1) A U x) := by
  let hl1 : l - 1 ≤ l := Nat.sub_le l 1
  let z : Z l m := x' - x
  let u : E l := orthIso U (EuclideanSpace.single ⟨l - 1, by omega⟩ (1 : ℝ))
  let t : ℝ := (orthIso U).symm z.1 ⟨l - 1, by omega⟩
  let w0 : Z l m := t • (u, Matrix.toEuclideanLin A u)
  have hw0_mem : glueMK m l w0 ∈ graphLine hl A U := by
    rw [show w0 = t • (u, Matrix.toEuclideanLin A u) from rfl, map_smul]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
  have hdist :
      dist ((graphLine hl A U)ᗮ.starProjection (glueMK m l x'))
           ((graphLine hl A U)ᗮ.starProjection (glueMK m l x)) =
        ‖(graphLine hl A U)ᗮ.starProjection (glueMK m l (z - w0))‖ := by
    have hsub1 : (graphLine hl A U)ᗮ.starProjection (glueMK m l x') -
        (graphLine hl A U)ᗮ.starProjection (glueMK m l x) =
        (graphLine hl A U)ᗮ.starProjection (glueMK m l z) := by
      rw [← map_sub, ← map_sub]
    have hsub2 : (graphLine hl A U)ᗮ.starProjection (glueMK m l (z - w0)) =
        (graphLine hl A U)ᗮ.starProjection (glueMK m l z) := by
      rw [map_sub (glueMK m l) z w0,
        map_sub ((graphLine hl A U)ᗮ.starProjection) (glueMK m l z) (glueMK m l w0),
        lp_starProjection_orth_eq_zero _ hw0_mem, sub_zero]
    rw [dist_eq_norm, hsub1, hsub2]
  have h1 : (proj hl1 A U x' - proj hl1 A U x).1 = coords hl1 U z.1 := by
    ext i
    simp [proj, coords, z, map_sub]
  have h2 : (proj hl1 A U x' - proj hl1 A U x).2 = (z - w0).2 := by
    have hlin : Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x'.1) -
        Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x.1) =
        Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U z.1) := by
      rw [← map_sub]
      exact congrArg (Matrix.toEuclideanLin (freeColumns hl1 A U)) h1
    change (PA A x' + Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x'.1)) -
        (PA A x + Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x.1)) =
      z.2 - t • Matrix.toEuclideanLin A u
    have hpa := lp_PA_sub A x' x
    have hmul := lp_mul_eq_last_add_freeColumns hl A U z.1
    calc (PA A x' + Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x'.1)) -
          (PA A x + Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x.1))
        = (PA A x' - PA A x) +
            (Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x'.1) -
             Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U x.1)) := by abel
      _ = (z.2 - Matrix.toEuclideanLin A z.1) +
            Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U z.1) := by
            rw [hpa, hlin]; rfl
      _ = (z.2 - (t • Matrix.toEuclideanLin A u +
            Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U z.1))) +
            Matrix.toEuclideanLin (freeColumns hl1 A U) (coords hl1 U z.1) := by
            rw [hmul]
      _ = z.2 - t • Matrix.toEuclideanLin A u := by abel
  have hnorm_eq : ‖z - w0‖ = dist (proj hl1 A U x') (proj hl1 A U x) := by
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, h1, h2]
    congr 1
    exact lp_norm_sub_last_coord hl U z.1
  rw [hdist]
  calc ‖(graphLine hl A U)ᗮ.starProjection (glueMK m l (z - w0))‖
      ≤ ‖glueMK m l (z - w0)‖ := lp_norm_starProjection_le _ _
    _ ≤ 2 * ‖z - w0‖ := lp_norm_glueMK_le (z - w0)
    _ = 2 * dist (proj hl1 A U x') (proj hl1 A U x) := by rw [hnorm_eq]

private lemma lp_cellPre_subset_lineBall {l m : ℕ} (hl : 1 ≤ l) (ω : Draw l m) (n : ℕ) :
    let C1 : ℝ := 2 * (Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1)
    cellPre (Nat.sub_le l 1) ω n ⊆
      {x | dist ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l x))
        ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l ω.1.2)) ≤ C1 * side n} := by
  intro C1 x' hx'
  change dist _ _ ≤ C1 * side n
  have hmem : proj (Nat.sub_le l 1) ω.1.1 ω.2 ω.1.2 ∈
      spatialCube n (spatialCell n (proj (Nat.sub_le l 1) ω.1.1 ω.2 ω.1.2)) :=
    lp_mem_spatialCube_self n _
  have hdist_proj : dist (proj (Nat.sub_le l 1) ω.1.1 ω.2 x')
      (proj (Nat.sub_le l 1) ω.1.1 ω.2 ω.1.2) ≤
      (Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1) * side n := by
    have h0 := spatialCube_dist_le hx' hmem
    rw [← lp_side_eq_zpow n] at h0
    nlinarith [side_pos n]
  have h0 := lp_starProjection_dist_le_proj hl ω.1.1 ω.2 x' ω.1.2
  calc dist ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l x'))
        ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l ω.1.2))
      ≤ 2 * dist (proj (Nat.sub_le l 1) ω.1.1 ω.2 x')
          (proj (Nat.sub_le l 1) ω.1.1 ω.2 ω.1.2) := h0
    _ ≤ 2 * ((Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1) * side n) := by linarith
    _ = C1 * side n := by ring

private lemma lp_Qcell_lintegral_le_lineMass {l m : ℕ} (hl : 1 ≤ l) (R : Chart l m) (ω : Draw l m)
    (n : ℕ) :
    let C1 : ℝ := 2 * (Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1)
    (∫⁻ C : Mat (l - 1) m, R.σ (replaceColumns ω.1.1 ω.2 C) (cellPre (Nat.sub_le l 1) ω n)
      ∂matrixVolume (l - 1) m) ≤ lineMass hl R ω (C1 * side n) := by
  intro C1
  unfold lineMass
  exact lintegral_mono fun C => measure_mono (lp_cellPre_subset_lineBall hl ω n)

private lemma lp_measurable_q {l m : ℕ} (Q : Chart l m) (n : ℕ) : Measurable (Q.q n) :=
  ((measurable_of_countable (fun q ↦ Q.avg (spatialCube n q))).comp
    ((measurable_spatialCell n).comp measurable_snd)).ennreal_toReal

/-- The sampled cell of the quotient by the last column has positive average mass. -/
private lemma lp_Qcell_pos_ae {l m : ℕ} (hl : 1 ≤ l) (R : Chart l m) {B : ℝ} (hB : 0 < B)
    (hξ : R.ξ = matrixLaw l m B) (hz : ∀ A ∉ matBox l m B, R.σ A = 0) :
    ∀ᵐ ω ∂draws R, ∀ n, 0 < Qcell R ω (l - 1) n := by
  have hlt : l - 1 < l := by omega
  obtain ⟨D, hD, hsupp⟩ := replace_support R hlt.le B hB hz
  have : SFinite (matrixVolume (l - 1) m) := by unfold matrixVolume; infer_instance
  rw [ae_all_iff]
  intro n
  have hpos : MeasurableSet {ω : Draw l m | 0 < Qcell R ω (l - 1) n} :=
    measurableSet_lt measurable_const (measurable_Qcell R hlt measurable_replaceColumns_joint n)
  have hneg : MeasurableSet {ω : Draw l m | ¬ 0 < Qcell R ω (l - 1) n} := hpos.compl
  rw [ae_iff, draws, Measure.prod_apply_symm hneg, ← lintegral_zero (μ := frameLaw l)]
  refine lintegral_congr_ae (ae_of_all _ fun U => ?_)
  -- With the frame fixed, average over the free columns first.
  have hm : MeasurableSet {p : Sample l m | 0 < Qcell R (p, U) (l - 1) n} :=
    measurable_prodMk_right hpos
  have main : ∀ᵐ p ∂R.joint, 0 < Qcell R (p, U) (l - 1) n := by
    apply (joint_full_iff R hξ hz hm).2
    apply (replace_ae_iff hlt.le U (measurable_fiber_ae R hm)).1
    refine ae_of_all _ fun A => ?_
    let Q := quotientChart R hlt.le A U D
    have hzero : ∀ C ∉ matBox (l - 1) m D, Q.σ C = 0 := by
      intro C hC
      change (R.σ (replaceColumns A U C)).map _ = 0
      rw [hsupp A U C hC, Measure.map_zero]
    have hr := (joint_full_iff Q (B := D) rfl hzero (f := fun p => 0 < Q.q n p)
      (measurableSet_lt measurable_const (lp_measurable_q Q n))).1 (Q.q_pos_ae_all.mono fun _ h => h n)
    filter_upwards [hr] with C hC
    have hu : ∀ᵐ y ∂(R.σ (replaceColumns A U C)).map (proj hlt.le A U),
        0 < Q.q n (C, y) := hC
    filter_upwards [ae_of_ae_map (continuous_proj hlt.le A U).measurable.aemeasurable hu]
      with x hx
    exact (quotientChart_q R hlt A U D C x n (hsupp A U)) ▸ hx
  exact ae_iff.mp main

/-- LineProjection follows from the cited statement LineInput. The orthogonal projection off the
line is replaced by the quotient coordinates of the chart. -/
theorem line_projection (h : LineInput) : LineProjection := by
  intro m l R s D B M hm hl3 hs hsD hB hM hK hξ hz hσK hσbdd hσgrow havg
  have hl : 1 ≤ l := by omega
  have hl_lt : l - 1 < l := by omega
  have hline := h m l hl R s D B M hm hl3 hs hsD hB hM hK hξ hz hσK hσbdd hσgrow havg
  have hpos := lp_Qcell_pos_ae hl R hB hξ hz
  filter_upwards [hline, hpos] with ω hω_line hω_pos
  set target : ℝ := min ((m : ℝ) + l - 1) (s + ((l : ℝ) - 2) * ((D - s) / l))
  let C1 : ℝ := 2 * (Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1)
  have hC1 : 0 < C1 := by
    have h2 : 0 < Real.sqrt (max ((l - 1 : ℕ) : ℝ) (m : ℝ)) + 1 := by
      linarith [Real.sqrt_nonneg (max ((l - 1 : ℕ) : ℝ) (m : ℝ))]
    dsimp [C1]
    linarith
  intro ε hε
  let a : ℝ := target - ε / 2
  have ha_lt : a < target := by dsimp [a]; linarith
  have hε_lt : target - ε < a := by dsimp [a]; linarith
  have hr_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), lineMass hl R ω r ≤ ENNReal.ofReal (r ^ a) :=
    hω_line a ha_lt
  have hn_ev : ∀ᶠ n in atTop,
      lineMass hl R ω (C1 * side n) ≤ ENNReal.ofReal ((C1 * side n) ^ a) :=
    (lp_tendsto_const_mul_side hC1).eventually hr_ev
  have habs : ∀ᶠ n in atTop, C1 ^ a * side n ^ a ≤ side n ^ (target - ε) :=
    absorb_constant hε_lt
  filter_upwards [hn_ev, habs, eventually_gt_atTop 0] with n hn_line hn_abs hn_pos
  have hI_le : (∫⁻ C : Mat (l - 1) m, R.σ (replaceColumns ω.1.1 ω.2 C)
      (cellPre hl_lt.le ω n) ∂matrixVolume (l - 1) m) ≤ ENNReal.ofReal ((C1 * side n) ^ a) :=
    (lp_Qcell_lintegral_le_lineMass hl R ω n).trans hn_line
  have hQ_eq : Qcell R ω (l - 1) n =
      (∫⁻ C : Mat (l - 1) m, R.σ (replaceColumns ω.1.1 ω.2 C)
        (cellPre hl_lt.le ω n) ∂matrixVolume (l - 1) m).toReal := by
    unfold Qcell
    exact dite_eq_left hl_lt
  have hQ_pos : 0 < Qcell R ω (l - 1) n := hω_pos n
  have hQ_le : Qcell R ω (l - 1) n ≤ side n ^ (target - ε) := by
    rw [hQ_eq]
    have hpow_nonneg : 0 ≤ (C1 * side n) ^ a :=
      Real.rpow_nonneg (mul_nonneg hC1.le (side_pos n).le) a
    have h1 : (∫⁻ C : Mat (l - 1) m, R.σ (replaceColumns ω.1.1 ω.2 C)
        (cellPre hl_lt.le ω n) ∂matrixVolume (l - 1) m).toReal ≤ (C1 * side n) ^ a :=
      ENNReal.toReal_le_of_le_ofReal hpow_nonneg hI_le
    rw [Real.mul_rpow hC1.le (side_pos n).le] at h1
    exact h1.trans hn_abs
  exact (le_rate_iff hn_pos hQ_pos).mpr hQ_le

end NullSections
