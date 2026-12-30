-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.MatrixSplit
public import NullSections.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

attribute [local instance] matrixVolume_isAddHaarMeasure

private theorem col_proper (k m : ℕ) : ProperSpace (Mat k m) :=
  FiniteDimensional.proper ℝ (Mat k m)

attribute [local instance] col_proper

variable {k m : ℕ}

private def matOfLinearEquiv (k m : ℕ) : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m where
  toFun := Matrix.of
  invFun := Matrix.of.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matOfME (k m : ℕ) : (Fin m → Fin k → ℝ) ≃ᵐ Mat k m where
  toEquiv := Matrix.of
  measurable_toFun := (matOfLinearEquiv k m).toContinuousLinearEquiv.continuous.measurable
  measurable_invFun := (matOfLinearEquiv k m).toContinuousLinearEquiv.symm.continuous.measurable

private lemma me_symm_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) :
    MeasurePreserving e.symm ν μ :=
  ⟨e.symm.measurable, by
    rw [← h.map_eq, Measure.map_map e.symm.measurable e.measurable]
    have hcomp : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hcomp, Measure.map_id]⟩

private def rotFlatLE (V : Ortho k) (m : ℕ) :
    (Fin m × Fin k → ℝ) ≃ₗ[ℝ] (Fin m × Fin k → ℝ) where
  toFun f p := ∑ r : Fin k, f (p.1, r) * V.val r p.2
  invFun f p := ∑ r : Fin k, f (p.1, r) * (star V.val) r p.2
  left_inv f := by
    funext p
    rcases p with ⟨i, j⟩
    have hV : V.val * star V.val = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    calc ∑ r : Fin k, (∑ s : Fin k, f (i, s) * V.val s r) * (star V.val) r j
        = ∑ s : Fin k, f (i, s) * (∑ r : Fin k, V.val s r * (star V.val) r j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ s : Fin k, f (i, s) * (1 : Matrix (Fin k) (Fin k) ℝ) s j := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Matrix.mul_apply, hV]
      _ = f (i, j) := by simp [Matrix.one_apply]
  right_inv f := by
    funext p
    rcases p with ⟨i, j⟩
    have hV : star V.val * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
    calc ∑ r : Fin k, (∑ s : Fin k, f (i, s) * (star V.val) s r) * V.val r j
        = ∑ s : Fin k, f (i, s) * (∑ r : Fin k, (star V.val) s r * V.val r j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ s : Fin k, f (i, s) * (1 : Matrix (Fin k) (Fin k) ℝ) s j := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Matrix.mul_apply, hV]
      _ = f (i, j) := by simp [Matrix.one_apply]
  map_add' f g := by
    funext p
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext p
    simp [mul_assoc, Finset.mul_sum]

private def rotFlatME (V : Ortho k) (m : ℕ) :
    (Fin m × Fin k → ℝ) ≃ᵐ (Fin m × Fin k → ℝ) where
  toEquiv := (rotFlatLE V m).toEquiv
  measurable_toFun := (rotFlatLE V m).toContinuousLinearEquiv.continuous.measurable
  measurable_invFun := (rotFlatLE V m).toContinuousLinearEquiv.symm.continuous.measurable

private lemma rotFlatLE_symm_det (V : Ortho k) (m : ℕ) :
    |LinearMap.det ((rotFlatLE V m).symm : (Fin m × Fin k → ℝ) →ₗ[ℝ] (Fin m × Fin k → ℝ))| = 1 := by
  let M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ :=
    Matrix.of fun p q => if p.1 = q.1 then V.val p.2 q.2 else 0
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m × Fin k)) (Pi.basisFun ℝ (Fin m × Fin k))
      ((rotFlatLE V m).symm : (Fin m × Fin k → ℝ) →ₗ[ℝ] (Fin m × Fin k → ℝ)) = M := by
    ext p q
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change ∑ r : Fin k, (Pi.single (i₂, j₂) (1 : ℝ) : Fin m × Fin k → ℝ) (i₁, r) * (star V.val) r j₁ =
      if i₁ = i₂ then V.val j₁ j₂ else 0
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [if_pos rfl, Finset.sum_eq_single j₂]
      · simp [Pi.single_apply, Matrix.star_apply]
      · intro r _ hr
        have hne : (i₁, r) ≠ (i₁, j₂) := fun h => hr (congrArg Prod.snd h)
        simp [Pi.single_apply, hne]
      · intro hj
        exact absurd (Finset.mem_univ j₂) hj
    · rw [if_neg h12]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (i₁, r) ≠ (i₂, j₂) := fun h => h12 (congrArg Prod.fst h)
      simp [Pi.single_apply, hne]
  have hM_orth : M * star M = 1 := by
    have hV : V.val * star V.val = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    ext p q
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, M, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases h12 : i₁ = i₂
    · subst h12
      have hsum : ∑ i : Fin m, ∑ j : Fin k,
          (if i₁ = i then V.val j₁ j else 0) * (if i₁ = i then V.val j₂ j else 0) =
          ∑ j : Fin k, V.val j₁ j * (star V.val) j j₂ := by
        rw [Finset.sum_eq_single i₁]
        · simp [Matrix.star_apply]
        · intro i _ hi
          simp [hi.symm]
        · intro hi
          exact absurd (Finset.mem_univ i₁) hi
      rw [hsum, ← Matrix.mul_apply, hV]
      simp [Matrix.one_apply]
    · have hsum : ∑ i : Fin m, ∑ j : Fin k,
          (if i₁ = i then V.val j₁ j else 0) * (if i₂ = i then V.val j₂ j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : i₁ = i
        · have h2 : i₂ ≠ i := fun h2 => h12 (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [hsum]
      simp [Matrix.one_apply, h12]
  have hdet : LinearMap.det ((rotFlatLE V m).symm : (Fin m × Fin k → ℝ) →ₗ[ℝ] (Fin m × Fin k → ℝ)) =
      M.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m × Fin k)), hmat]
  rw [hdet]
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2
        = M.det * M.det := sq _
      _ = M.det * (star M).det := by
          rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, star_trivial]
      _ = (M * star M).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ).det := by rw [hM_orth]
      _ = 1 := Matrix.det_one
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private lemma rotFlatME_mp (V : Ortho k) (m : ℕ) :
    MeasurePreserving (rotFlatME V m) volume volume := by
  refine ⟨(rotFlatME V m).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (rotFlatME V m).measurable hs]
  have hpre : (rotFlatME V m : (Fin m × Fin k → ℝ) → (Fin m × Fin k → ℝ)) ⁻¹' s =
      ((rotFlatLE V m).symm : (Fin m × Fin k → ℝ) →ₗ[ℝ] (Fin m × Fin k → ℝ)) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨rotFlatLE V m x, hx, (rotFlatLE V m).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change (rotFlatLE V m) ((rotFlatLE V m).symm y) ∈ s
      rwa [(rotFlatLE V m).apply_symm_apply]
  rw [hpre, Measure.addHaar_image_linearMap volume
      ((rotFlatLE V m).symm : (Fin m × Fin k → ℝ) →ₗ[ℝ] (Fin m × Fin k → ℝ)) s,
    rotFlatLE_symm_det V m, ENNReal.ofReal_one, one_mul]

private def uncurryLE (n m : ℕ) : (Fin m → Fin n → ℝ) ≃ₗ[ℝ] (Fin m × Fin n → ℝ) where
  toFun A p := A p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def uncurryME (n m : ℕ) : (Fin m → Fin n → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) where
  toEquiv := (uncurryLE n m).toEquiv
  measurable_toFun := (uncurryLE n m).toContinuousLinearEquiv.continuous.measurable
  measurable_invFun := (uncurryLE n m).toContinuousLinearEquiv.symm.continuous.measurable

private lemma uncurryME_mp (n m : ℕ) :
    MeasurePreserving (uncurryME n m) volume volume := by
  refine ⟨(uncurryME n m).measurable, ?_⟩
  change (volume : Measure (Fin m → Fin n → ℝ)).map (uncurryME n m) =
    Measure.pi (fun _ : Fin m × Fin n => (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (uncurryME n m).measurable (MeasurableSet.univ_pi hs)]
  have hpre : uncurryME n m ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext A
    simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rfl
  rw [hpre]
  change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (Set.univ.pi fun i => Set.univ.pi fun j => s (i, j)) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Fin m × Fin n => (volume : Measure ℝ) (s p))).symm

private def splitFlatLE (k' m : ℕ) :
    (Fin m × Fin (k' + 1) → ℝ) ≃ₗ[ℝ] (Fin m → Fin 1 → ℝ) × (Fin m → Fin k' → ℝ) where
  toFun f := (fun i _ => f (i, 0), fun i j => f (i, j.succ))
  invFun p q := Fin.cases (p.1 q.1 0) (p.2 q.1) q.2
  left_inv f := by
    funext q
    rcases q with ⟨i, j⟩
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i j
      rw [Fin.eq_zero j]
      simp
    · funext i j
      simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def splitFlatME (k' m : ℕ) :
    (Fin m × Fin (k' + 1) → ℝ) ≃ᵐ (Fin m → Fin 1 → ℝ) × (Fin m → Fin k' → ℝ) where
  toEquiv := (splitFlatLE k' m).toEquiv
  measurable_toFun := (splitFlatLE k' m).toContinuousLinearEquiv.continuous.measurable
  measurable_invFun := (splitFlatLE k' m).toContinuousLinearEquiv.symm.continuous.measurable

private lemma splitFlatME_symm_mp (k' m : ℕ) :
    MeasurePreserving (splitFlatME k' m).symm (volume.prod volume) volume := by
  refine ⟨(splitFlatME k' m).symm.measurable, ?_⟩
  change ((volume : Measure (Fin m → Fin 1 → ℝ)).prod (volume : Measure (Fin m → Fin k' → ℝ))).map
      (splitFlatME k' m).symm =
    Measure.pi (fun _ : Fin m × Fin (k' + 1) => (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (splitFlatME k' m).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitFlatME k' m).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m => Set.univ.pi fun _ : Fin 1 => s (i, 0)) ×ˢ
      (Set.univ.pi fun i : Fin m => Set.univ.pi fun j : Fin k' => s (i, j.succ)) := by
    ext ⟨C, F⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · rw [Fin.eq_zero j]
        have h0 : Fin.cases (C i 0) (F i) (0 : Fin (k' + 1)) ∈ s (i, 0) := h (i, 0)
        simpa using h0
      · have hj : Fin.cases (C i 0) (F i) j.succ ∈ s (i, j.succ) := h (i, j.succ)
        simpa using hj
    · rintro ⟨h1, h2⟩ ⟨i, j⟩
      change Fin.cases (C i 0) (F i) j ∈ s (i, j)
      refine Fin.cases ?_ ?_ j
      · simpa using h1 i 0
      · intro r
        simpa using h2 i r
  rw [hpre, Measure.prod_prod]
  change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) _ *
      Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin k' => (volume : Measure ℝ))) _ = _
  rw [Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.pi_pi, Fin.prod_univ_one]
  rw [← Finset.prod_mul_distrib]
  have hprod : ∀ i : Fin m,
      (volume : Measure ℝ) (s (i, 0)) * ∏ j : Fin k', (volume : Measure ℝ) (s (i, j.succ)) =
        ∏ j : Fin (k' + 1), (volume : Measure ℝ) (s (i, j)) := fun i =>
    (Fin.prod_univ_succ fun j : Fin (k' + 1) => (volume : Measure ℝ) (s (i, j))).symm
  simp_rw [hprod]
  exact (Fintype.prod_prod_type (fun p : Fin m × Fin (k' + 1) => (volume : Measure ℝ) (s p))).symm

private lemma splitFlatME_mp (k' m : ℕ) :
    MeasurePreserving (splitFlatME k' m) volume (volume.prod volume) :=
  me_symm_mp (splitFlatME k' m).symm (splitFlatME_symm_mp k' m)

/-- Splitting off the column in the direction of the normal preserves volume. -/
theorem column_split (hk : 1 ≤ k) (V : Ortho k) :
    ∃ e : Mat k m ≃ᵐ Mat 1 m × Mat (k-1) m,
      MeasurePreserving e (matrixVolume k m) ((matrixVolume 1 m).prod (matrixVolume (k-1) m)) ∧
      ∀ (C C' : Mat 1 m) (F : Mat (k-1) m), replaceColumns (e.symm (C,F)) V C' = e.symm (C',F) := by
  cases k with
  | zero => omega
  | succ k' =>
    let e1 : Mat (k' + 1) m ≃ᵐ (Fin m → Fin (k' + 1) → ℝ) := (matOfME (k' + 1) m).symm
    let e2 : (Fin m → Fin (k' + 1) → ℝ) ≃ᵐ (Fin m × Fin (k' + 1) → ℝ) := uncurryME (k' + 1) m
    let e3 : (Fin m × Fin (k' + 1) → ℝ) ≃ᵐ (Fin m × Fin (k' + 1) → ℝ) := rotFlatME V m
    let e4 : (Fin m × Fin (k' + 1) → ℝ) ≃ᵐ (Fin m → Fin 1 → ℝ) × (Fin m → Fin k' → ℝ) :=
      splitFlatME k' m
    let e5 : (Fin m → Fin 1 → ℝ) × (Fin m → Fin k' → ℝ) ≃ᵐ Mat 1 m × Mat k' m :=
      (matOfME 1 m).prodCongr (matOfME k' m)
    let e : Mat (k' + 1) m ≃ᵐ Mat 1 m × Mat k' m := (((e1.trans e2).trans e3).trans e4).trans e5
    refine ⟨e, ?_, ?_⟩
    · have h1 : MeasurePreserving e1 (matrixVolume (k' + 1) m) volume :=
        me_symm_mp (matOfME (k' + 1) m) ⟨(matOfME (k' + 1) m).measurable, rfl⟩
      have h2 : MeasurePreserving e2 volume volume := uncurryME_mp (k' + 1) m
      have h3 : MeasurePreserving e3 volume volume := rotFlatME_mp V m
      have h4 : MeasurePreserving e4 volume (volume.prod volume) := splitFlatME_mp k' m
      have h5 : MeasurePreserving e5 (volume.prod volume)
          ((matrixVolume 1 m).prod (matrixVolume k' m)) :=
        MeasurePreserving.prod
          ⟨(matOfME 1 m).measurable, rfl⟩
          ⟨(matOfME k' m).measurable, rfl⟩
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    · intro C C' F
      let comb : Mat 1 m → Mat k' m → Mat (k' + 1) m := fun X Y =>
        Matrix.of fun i => Fin.cases (X i 0) (Y i)
      have he_symm : ∀ (X : Mat 1 m) (Y : Mat k' m),
          e.symm (X, Y) = comb X Y * star V.val := by
        intro X Y
        ext i j
        change ∑ r : Fin (k' + 1), Fin.cases (X i 0) (Y i) r * (star V.val) r j =
          (comb X Y * star V.val) i j
        simp [comb, Matrix.mul_apply]
      have hmul : comb C F * star V.val * V.val = comb C F := by
        rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp V.2, Matrix.mul_one]
      rw [he_symm C F, he_symm C' F]
      unfold replaceColumns
      congr 1
      ext i j
      refine Fin.cases ?_ ?_ j
      · simp [comb]
      · intro r
        simp [hmul, comb]

/-- At a displacement with normal component at least t, the output condition confines the free
column to a set of volume at most K (ρ/t)^m. -/
theorem column_slab (k m : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Ortho k) (A : Mat k m) (h : E k) (z : E m) (ρ t : ℝ),
      0 ≤ ρ → 0 < t → t ≤ |inner ℝ (normal hk V) h| →
      matrixVolume 1 m {C | ‖z - Matrix.toEuclideanLin (replaceColumns A V C) h‖ ≤ ρ} ≤
        ENNReal.ofReal (K*(ρ/t)^m) := by
  refine ⟨(2 : ℝ) ^ m, by positivity, ?_⟩
  intro V A h z ρ t hρ ht ht_le
  set u : E 1 := coords hk V h
  set w : E m := (proj hk A V (h, z)).2
  set lam : ℝ := u 0
  have hlam_abs : |lam| = |inner ℝ (normal hk V) h| := by
    rw [← coords_one hk V h]
    change |u 0| = ‖u‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have hlam_ge : t ≤ |lam| := hlam_abs.symm ▸ ht_le
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le ht hlam_ge
  have hlam_ne : lam ≠ 0 := abs_pos.mp hlam_pos
  set r : ℝ := ρ / t
  have hr : 0 ≤ r := div_nonneg hρ ht.le
  let box : Set (Fin m → Fin 1 → ℝ) :=
    Set.univ.pi fun i => Set.univ.pi fun _ : Fin 1 => Set.Icc (w i / lam - r) (w i / lam + r)
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  let T : Set (Mat 1 m) := (matOfME 1 m).symm ⁻¹' box
  have hT_meas : MeasurableSet T := (matOfME 1 m).symm.measurable hbox_meas
  have hsub : {C : Mat 1 m | ‖z - Matrix.toEuclideanLin (replaceColumns A V C) h‖ ≤ ρ} ⊆ T := by
    intro C hC
    simp only [mem_setOf_eq] at hC
    have hPA : z - Matrix.toEuclideanLin (replaceColumns A V C) h =
        w - Matrix.toEuclideanLin C u := by
      change PA (replaceColumns A V C) (h, z) = PA C (proj hk A V (h, z))
      exact (output_proj_replaceColumns hk A V C (h, z)).symm
    rw [hPA] at hC
    change (Matrix.of.symm C) ∈ box
    simp only [box, mem_univ_pi]
    intro i j
    rw [Fin.eq_zero j]
    have hcoord : |w i - C i 0 * lam| ≤ ρ := by
      have h1 : ‖(w - Matrix.toEuclideanLin C u) i‖ ≤ ‖w - Matrix.toEuclideanLin C u‖ :=
        PiLp.norm_apply_le _ i
      have h2 : (w - Matrix.toEuclideanLin C u) i = w i - C i 0 * lam := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, lam]
      rw [h2, Real.norm_eq_abs] at h1
      exact h1.trans hC
    have habs : |C i 0 - w i / lam| ≤ r := by
      have hdiv : C i 0 - w i / lam = (C i 0 * lam - w i) / lam := by
        rw [sub_div, mul_div_cancel_right₀ _ hlam_ne]
      rw [hdiv, abs_div, abs_sub_comm, div_le_div_iff₀ hlam_pos ht]
      exact mul_le_mul hcoord hlam_ge ht.le hρ
    have hmem := abs_sub_le_iff.mp habs
    change w i / lam - r ≤ C i 0 ∧ C i 0 ≤ w i / lam + r
    exact ⟨by linarith, by linarith⟩
  calc matrixVolume 1 m {C | ‖z - Matrix.toEuclideanLin (replaceColumns A V C) h‖ ≤ ρ}
      ≤ matrixVolume 1 m T := measure_mono hsub
    _ = (volume : Measure (Fin m → Fin 1 → ℝ)) (Matrix.of ⁻¹' T) :=
        Measure.map_apply (matOfME 1 m).measurable hT_meas
    _ = (volume : Measure (Fin m → Fin 1 → ℝ)) box := by
        congr 1
    _ = ∏ i : Fin m, (volume : Measure ℝ) (Set.Icc (w i / lam - r) (w i / lam + r)) := by
        change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) box = _
        rw [Measure.pi_pi]
        simp_rw [Measure.pi_pi, Fin.prod_univ_one]
    _ = ∏ _ : Fin m, ENNReal.ofReal (2 * r) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ m * (ρ / t) ^ m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r), mul_pow]

end NullSections
