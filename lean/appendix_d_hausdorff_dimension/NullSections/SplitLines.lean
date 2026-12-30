-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlagShear

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.SplitLines

/-! ### Splitting off the last graph direction

The first h coordinates are projected against a center V₀ and a row c. The
remaining one-dimensional graph parameter v then gives the original direction
with columns (V₀ - v * c, v). All parameter measures are ordinary box volumes.
-/

variable {h m : ℕ}

/-- The first h coordinates, including the empty block when h = 0. -/
def first (w : E (h+1)) : E h := WithLp.toLp 2 fun i ↦ w i.castSucc

/-- The last coordinate, as a vector in the one-dimensional Euclidean space. -/
def last (w : E (h+1)) : E 1 := WithLp.toLp 2 fun _ ↦ w (Fin.last h)

def cols (U : Mat (h+1) m) : Mat h m := Matrix.of fun i j ↦ U i j.castSucc

def line (U : Mat (h+1) m) : Mat 1 m := Matrix.of fun i _ ↦ U i (Fin.last h)

/-- Adjoin the single column v to the right of V. -/
def join (V : Mat h m) (v : Mat 1 m) : Mat (h+1) m :=
  Matrix.of fun i ↦ Fin.append (V i) (v i)

@[simp] theorem join_castSucc (V : Mat h m) (v : Mat 1 m) (i : Fin m) (j : Fin h) :
    join V v i j.castSucc = V i j :=
  Fin.append_left (V i) (v i) j

@[simp] theorem join_last (V : Mat h m) (v : Mat 1 m) (i : Fin m) :
    join V v i (Fin.last h) = v i 0 :=
  Fin.append_right (V i) (v i) 0

@[simp] theorem join_cols_line (U : Mat (h+1) m) : join (cols U) (line U) = U := by
  ext i j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · rw [join_last]; rfl
  · rw [join_castSucc]; rfl

theorem toEuclideanLin_join (V : Mat h m) (v : Mat 1 m) (w : E (h+1)) :
    Matrix.toEuclideanLin (join V v) w =
      Matrix.toEuclideanLin V (first w) + Matrix.toEuclideanLin v (last w) := by
  ext i
  change (∑ j : Fin (h+1), join V v i j * w j) =
    (∑ j : Fin h, V i j * w j.castSucc) + ∑ j : Fin 1, v i j * w (Fin.last h)
  simp [Fin.sum_univ_castSucc]

/-- The intermediate chart keeps the last coordinate after subtracting c w'. -/
def chart (V₀ : Mat h m) (c : Mat h 1) (p : E m × E (h+1)) : E m × E 1 :=
  (p.1 - Matrix.toEuclideanLin V₀ (first p.2), last p.2 - Matrix.toEuclideanLin c (first p.2))

theorem continuous_first : Continuous (first (h := h)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)

theorem continuous_last : Continuous (last (h := h)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last h)).continuous)

theorem continuous_chart (V₀ : Mat h m) (c : Mat h 1) : Continuous (chart V₀ c) :=
  (continuous_fst.sub ((Matrix.toEuclideanLin V₀).continuous_of_finiteDimensional.comp
    (continuous_first.comp continuous_snd))).prodMk
  ((continuous_last.comp continuous_snd).sub
    ((Matrix.toEuclideanLin c).continuous_of_finiteDimensional.comp
      (continuous_first.comp continuous_snd)))

theorem project_chart (V₀ : Mat h m) (c : Mat h 1) (v : Mat 1 m) (p : E m × E (h+1)) :
    FlagShear.project v (chart V₀ c p) = FlagShear.project (join (V₀ - v * c) v) p := by
  simp only [FlagShear.project, chart, toEuclideanLin_join, map_sub, LinearMap.sub_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  abel

@[simp] theorem project_chart_add (V : Mat h m) (c : Mat h 1) (v : Mat 1 m)
    (p : E m × E (h+1)) :
    FlagShear.project v (chart (V + v * c) c p) = FlagShear.project (join V v) p := by
  rw [project_chart, add_sub_cancel_right]

theorem project_split (U : Mat (h+1) m) (c : Mat h 1) (p : E m × E (h+1)) :
    FlagShear.project (line U) (chart (cols U + line U * c) c p) = FlagShear.project U p := by
  rw [project_chart_add, join_cols_line]

theorem map_project (μ : Measure (E m × E (h+1))) (V₀ : Mat h m) (c : Mat h 1) (v : Mat 1 m) :
    (μ.map (chart V₀ c)).map (FlagShear.project v) =
      μ.map (FlagShear.project (join (V₀ - v * c) v)) := by
  rw [Measure.map_map (FlagShear.continuous_project v).measurable
    (continuous_chart V₀ c).measurable]
  exact congrArg (fun g ↦ μ.map g) (funext (project_chart V₀ c v))

@[simp] theorem map_project_add (μ : Measure (E m × E (h+1))) (V : Mat h m) (c : Mat h 1)
    (v : Mat 1 m) :
    (μ.map (chart (V + v * c) c)).map (FlagShear.project v) =
      μ.map (FlagShear.project (join V v)) := by
  rw [map_project, add_sub_cancel_right]

theorem map_project_split (μ : Measure (E m × E (h+1))) (U : Mat (h+1) m) (c : Mat h 1) :
    (μ.map (chart (cols U + line U * c) c)).map (FlagShear.project (line U)) =
      μ.map (FlagShear.project U) := by
  rw [map_project_add, join_cols_line]

/-! ### Matrix box volume under the column split -/

private theorem volume_append {a b : ℕ} (α : Type) [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (fun p : (Fin a → α) × (Fin b → α) ↦ Fin.append p.1 p.2) := by
  let e := MeasurableEquiv.arrowCongr' (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b))
    (MeasurableEquiv.refl α)
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ α)).symm
  have he : MeasurePreserving e :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _)
  have hf : MeasurePreserving f := volume_measurePreserving_sumPiEquivProdPi_symm _
  have h : (fun p : (Fin a → α) × (Fin b → α) ↦ Fin.append p.1 p.2) = e ∘ f := by
    funext p i
    change Fin.append p.1 p.2 i = f p (finSumFinEquiv.symm i)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]; rfl
    · rw [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]; rfl
  rw [h]
  exact he.comp hf

private theorem matrixVolume_eq (k n : ℕ) :
    matrixVolume k n = (volume : Measure (Fin n → Fin k → ℝ)) := by
  ext S hS
  have hm : Measurable (Matrix.of : (Fin n → Fin k → ℝ) → Mat k n) :=
    continuous_id.matrixOf.measurable
  rw [matrixVolume, Measure.map_apply hm hS]
  rfl

/-- Pair the two rows at each index and concatenate within each pair. -/
theorem volume_join :
    MeasurePreserving (fun p : Mat h m × Mat 1 m ↦ join p.1 p.2)
      ((matrixVolume h m).prod (matrixVolume 1 m)) (matrixVolume (h+1) m) := by
  rw [matrixVolume_eq, matrixVolume_eq, matrixVolume_eq]
  have hp := (volume_measurePreserving_arrowProdEquivProdArrow (Fin h → ℝ)
    (Fin 1 → ℝ) (Fin m)).symm
  have ha := volume_preserving_pi (fun _ : Fin m ↦ volume_append (a := h) (b := 1) ℝ)
  exact ha.comp hp

private theorem measurableSet_matBox (k n : ℕ) (B : ℝ) : MeasurableSet (matBox k n B) := by
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_id.matrix_elem i j).abs continuous_const).measurableSet

private local instance sfinite_matrixVolume (k n : ℕ) : SFinite (matrixVolume k n) := by
  rw [matrixVolume_eq]
  exact inferInstanceAs (SFinite (volume : Measure (Fin n → Fin k → ℝ)))

private theorem law_of_box {k n l r a b : ℕ} {g : Mat k n × Mat l r → Mat a b}
    (hg : MeasurePreserving g ((matrixVolume k n).prod (matrixVolume l r)) (matrixVolume a b))
    (B : ℝ)
    (he : g ⁻¹' matBox a b B = matBox k n B ×ˢ matBox l r B) :
    MeasurePreserving g ((matrixLaw k n B).prod (matrixLaw l r B)) (matrixLaw a b B) := by
  refine ⟨hg.measurable, ?_⟩
  rw [matrixLaw, matrixLaw, matrixLaw, Measure.prod_restrict, ← he,
    ← Measure.restrict_map hg.measurable (measurableSet_matBox a b B)]
  exact congrArg (fun ν : Measure (Mat a b) ↦ ν.restrict (matBox a b B)) hg.map_eq

/-- Ordinary box volume factors over the first h columns and the last column. -/
theorem join_law (B : ℝ) :
    MeasurePreserving (fun p : Mat h m × Mat 1 m ↦ join p.1 p.2)
      ((matrixLaw h m B).prod (matrixLaw 1 m B)) (matrixLaw (h+1) m B) := by
  refine law_of_box volume_join B ?_
  ext p
  change (∀ i j, |join p.1 p.2 i j| ≤ B) ↔
    (∀ i j, |p.1 i j| ≤ B) ∧ (∀ i j, |p.2 i j| ≤ B)
  constructor
  · intro hp
    refine ⟨fun i j ↦ by simpa using hp i j.castSucc, fun i j ↦ ?_⟩
    simpa [Subsingleton.elim j 0] using hp i (Fin.last h)
  · rintro ⟨hV, hv⟩ i j
    refine Fin.lastCases ?_ (fun a ↦ ?_) j
    · simpa using hv i 0
    · simpa using hV i a

attribute [local instance] matrixLaw_isFinite

theorem lintegral_join (B : ℝ) {f : Mat (h+1) m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f U ∂matrixLaw (h+1) m B) =
      ∫⁻ V, ∫⁻ v, f (join V v) ∂matrixLaw 1 m B ∂matrixLaw h m B := by
  have hp := join_law (h := h) (m := m) B
  rw [← hp.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp hp.measurable).aemeasurable

/-! ### Transfer of the ordinary average -/

theorem half_mass (h : ℕ) : matrixLaw h 1 (1/2) univ = 1 := by
  rw [FlagShear.matrixLaw_univ]
  norm_num

/-- Inserting the independent row does not change the integral. -/
theorem lintegral_join_half {f : Mat (h+1) m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f U ∂matrixLaw (h+1) m 1) =
      ∫⁻ V, ∫⁻ _c, ∫⁻ v, f (join V v)
        ∂matrixLaw 1 m 1 ∂matrixLaw h 1 (1/2) ∂matrixLaw h m 1 := by
  rw [lintegral_join 1 hf]
  simp only [lintegral_const, half_mass, mul_one]

private theorem law_mono {k n : ℕ} {B B' : ℝ} (hb : B ≤ B') :
    matrixLaw k n B ≤ matrixLaw k n B' :=
  Measure.restrict_mono_set _ (fun _ hA i j ↦ (hA i j).trans hb)

private theorem lintegral_neg_row (g : Mat h 1 → ℝ≥0∞) :
    (∫⁻ c, g (-c) ∂matrixLaw h 1 1) = ∫⁻ c, g c ∂matrixLaw h 1 1 := by
  have hp : MeasurePreserving Neg.neg (matrixVolume h 1) (matrixVolume h 1) := by
    rw [matrixVolume_eq]
    exact Measure.measurePreserving_neg (volume : Measure (Fin 1 → Fin h → ℝ))
  have he : Neg.neg ⁻¹' matBox h 1 1 = matBox h 1 1 := by
    ext c
    simp [matBox]
  have ht := hp.setLIntegral_comp_preimage_emb measurableEmbedding_neg g (matBox h 1 1)
  rw [he] at ht
  exact ht

/-- Average over the center of radius two, the unit row and the unit column.
The estimate holds in every dimension and allows infinite integrals. -/
theorem lintegral_le {f : Mat (h+1) m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f U ∂matrixLaw (h+1) m 1) ≤
      ∫⁻ V₀, ∫⁻ c, ∫⁻ v, f (join (V₀ - v * c) v)
        ∂matrixLaw 1 m 1 ∂matrixLaw h 1 1 ∂matrixLaw h m 2 := by
  -- The existing shear translates by -v*c. Reflect c in the final integral
  -- to obtain the center V₀ = V + v*c.
  let g : FlagShear.Params h m 1 → ℝ≥0∞ := fun p ↦ f (join (FlagShear.direction p) p.2.2)
  have hg : Measurable g := hf.comp (volume_join.measurable.comp
    (FlagShear.measurable_direction.prodMk (measurable_snd.comp measurable_snd)))
  rw [lintegral_join_half hf]
  calc
    _ ≤ ∫⁻ V, ∫⁻ _c, ∫⁻ v, f (join V v)
        ∂matrixLaw 1 m 1 ∂matrixLaw h 1 1 ∂matrixLaw h m 1 :=
      lintegral_mono fun _ ↦ lintegral_mono' (law_mono (by norm_num)) le_rfl
    _ ≤ ∫⁻ V₀, ∫⁻ c, ∫⁻ v, f (join (V₀ + v * c) v)
        ∂matrixLaw 1 m 1 ∂matrixLaw h 1 1 ∂matrixLaw h m 2 := by
      simpa only [g, FlagShear.direction, sub_add_cancel, Nat.cast_one, one_add_one_eq_two]
        using FlagShear.lintegral_le 1 hg
    _ = _ := by
      refine lintegral_congr fun V₀ ↦ ?_
      rw [← lintegral_neg_row (fun c ↦ ∫⁻ v, f (join (V₀ + v * c) v) ∂matrixLaw 1 m 1)]
      simp only [Matrix.mul_neg, sub_eq_add_neg]

/-! ### The intermediate chart as a single graph projection -/

/-- Stack the two row blocks with the same sign, since both are subtracted. -/
def stack (V₀ : Mat h m) (c : Mat h 1) : Mat h (m+1) :=
  Matrix.of (Fin.append (fun i ↦ V₀ i) (fun i ↦ c i))

/-- Move the last coordinate next to x, leaving the first h coordinates as input. -/
def regroup (p : E m × E (h+1)) : E (m+1) × E h :=
  (glueMK m 1 (last p.2, p.1), first p.2)

theorem continuous_regroup : Continuous (regroup (h := h) (m := m)) :=
  ((glueMK m 1).continuous.comp ((continuous_last.comp continuous_snd).prodMk
    continuous_fst)).prodMk (continuous_first.comp continuous_snd)

theorem project_stack (V₀ : Mat h m) (c : Mat h 1) (p : E m × E (h+1)) :
    FlagShear.project (stack V₀ c) (regroup p) = glueMK m 1 (chart V₀ c p).swap := by
  ext i
  change Fin.append (fun i ↦ p.1 i) (fun i ↦ last p.2 i) i -
    (∑ j : Fin h, Fin.append (fun i ↦ V₀ i) (fun i ↦ c i) i j * first p.2 j) =
    Fin.append (fun i ↦ p.1 i - ∑ j : Fin h, V₀ i j * first p.2 j)
      (fun i ↦ last p.2 i - ∑ j : Fin h, c i j * first p.2 j) i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp

/-- The right-hand coordinate map is definitionally the flag coordinate map. -/
theorem map_project_stack (μ : Measure (E m × E (h+1))) (V₀ : Mat h m) (c : Mat h 1) :
    (μ.map regroup).map (FlagShear.project (stack V₀ c)) =
      (μ.map (chart V₀ c)).map (fun y ↦ glueMK m 1 y.swap) := by
  have hc : Measurable (fun y : E m × E 1 ↦ glueMK m 1 y.swap) :=
    ((glueMK m 1).continuous.comp continuous_swap).measurable
  rw [Measure.map_map (FlagShear.continuous_project _).measurable continuous_regroup.measurable,
    Measure.map_map hc (continuous_chart V₀ c).measurable]
  exact congrArg (fun g ↦ μ.map g) (funext (project_stack V₀ c))

theorem stack_law (B : ℝ) :
    MeasurePreserving (fun p : Mat h m × Mat h 1 ↦ stack p.1 p.2)
      ((matrixLaw h m B).prod (matrixLaw h 1 B)) (matrixLaw h (m+1) B) := by
  refine law_of_box ?_ B ?_
  · rw [matrixVolume_eq, matrixVolume_eq, matrixVolume_eq]
    exact volume_append (a := m) (b := 1) (Fin h → ℝ)
  · ext p
    change (∀ i j, |Fin.append (fun i ↦ p.1 i) (fun i ↦ p.2 i) i j| ≤ B) ↔
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ i j, |p.2 i j| ≤ B)
    constructor
    · intro hp
      exact ⟨fun i j ↦ by simpa using hp (Fin.castAdd 1 i) j,
        fun i j ↦ by simpa using hp (Fin.natAdd m i) j⟩
    · rintro ⟨hV, hc⟩ i
      refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
      · simpa using hV a
      · simpa using hc a

/-- Enlarge the row box to combine both outer averages at radius two. -/
theorem lintegral_stack_le {g : Mat h (m+1) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ V₀, ∫⁻ c, g (stack V₀ c) ∂matrixLaw h 1 1 ∂matrixLaw h m 2) ≤
      ∫⁻ W, g W ∂matrixLaw h (m+1) 2 := by
  have hp := stack_law (h := h) (m := m) 2
  have hs : Measurable (fun p : Mat h m × Mat h 1 ↦ g (stack p.1 p.2)) :=
    hg.comp hp.measurable
  rw [← hp.lintegral_comp hg, lintegral_prod _ hs.aemeasurable]
  exact lintegral_mono fun _ ↦ lintegral_mono' (law_mono (by norm_num)) le_rfl

end NullSections.SplitLines
