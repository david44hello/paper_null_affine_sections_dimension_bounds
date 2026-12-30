-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M : ℝ}

abbrev ClassOf (k m : ℕ) := ℕ → Chart k m → Prop

/-- Every admitted chart has the same individual constants and a uniform bound on the
total mass of the direction law. No support bound on the spatial set is needed here. -/
structure Common (R : ClassOf k m) (j : ℕ) (s B M : ℝ) : Prop where
  pos : 0 < M
  s_nonneg : 0 ≤ s
  valid : ∀ n P, R n P → P.Valid j s B M
  law : ∀ n P, R n P → P.ξ univ ≤ ENNReal.ofReal M

/-- A uniform upper bound for the fraction of bad samples. -/
def Tail (R : ClassOf k m) (E : ℕ → Chart k m → Set (Sample k m)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ P, R n P →
    P.joint (E n P) ≤ ENNReal.ofReal (side n ^ c) * P.mass

/-- Quantitative product estimate through any fixed depth. -/
def ProductTail (R : ClassOf k m) (z : ℝ) : Prop :=
  ∀ D ε : ℝ, 1 ≤ D → 0 < ε → Tail R (fun n P ↦ P.badProd n D ε z)

/-- Quantitative estimate with the original individual denominator. -/
def RatioTail (R : ClassOf k m) (z : ℝ) : Prop :=
  ∀ D ε : ℝ, 1 ≤ D → 0 < ε → Tail R (fun n P ↦ P.bad n D ε z)

variable {R : ClassOf k m}

theorem Tail.of_eventually {X Y : ℕ → Chart k m → Set (Sample k m)}
    (hx : Tail R X) (hy : ∀ᶠ n in atTop, ∀ P, R n P → Y n P ≤ᵐ[P.joint] X n P) :
    Tail R Y := by
  obtain ⟨c,hc,h⟩ := hx
  refine ⟨c,hc,?_⟩
  filter_upwards [hy,h] with n hn he P hP
  exact (measure_mono_ae (hn P hP)).trans (he P hP)

theorem ProductTail.mono {x y : ℝ} (hy : ProductTail R y) (hxy : x ≤ y) :
    ProductTail R x := by
  intro D ε hD hε
  apply (hy D ε hD hε).of_eventually
  refine Eventually.of_forall fun n P _ ↦ Eventually.of_forall fun p hp ↦ ?_
  obtain ⟨l,hl,h⟩ := hp
  exact ⟨l,hl,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (side_pos l) (side_le_one l) hxy)
    (Real.rpow_nonneg (side_pos n).le _)) h⟩

theorem Common.initial (H : Common R j s B M) : ProductTail R s := by
  intro D ε _ hε
  let C := Real.sqrt (max k m) + 1
  have hM := H.pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [absorb_constant (a := 0) (b := -ε) (C := M*M*C^s*M)
    (by linarith)] with n hn P hP
  rw [Real.rpow_zero, mul_one] at hn
  have hv := H.valid n P hP
  have hlaw := H.law n P hP
  have hmass : P.avg univ ≤ ENNReal.ofReal (M*M) := by
    rw [P.avg_apply MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _A, ENNReal.ofReal M ∂P.ξ := lintegral_mono_ae hv.bounded
      _ ≤ _ := by rw [lintegral_const, ENNReal.ofReal_mul hM.le]; gcongr
  have hg : AllScaleBallBound P.avg s (M*M) := by
    intro t ht ht1 x
    refine (hv.avg_growth hM.le t ht ht1 x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : (P.ξ univ).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM.le hlaw
    gcongr
  have hfst : ∀ᵐ p ∂P.joint, P.σ p.1 univ ≤ ENNReal.ofReal M := by
    let S := {A | P.σ A univ ≤ ENNReal.ofReal M}
    have hS : MeasurableSet S := (P.σ.measurable_coe MeasurableSet.univ) measurableSet_Iic
    change Prod.fst ⁻¹' S ∈ ae P.joint
    rw [mem_ae_iff, Chart.joint, jointSpatialMeasure_apply P.ξ P.σ (measurable_fst hS).compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hv.bounded] with A ha
    have he : Prod.mk A ⁻¹' ((Prod.fst ⁻¹' S : Set (Sample k m))ᶜ) = ∅ := by
      ext x; simp [S, ha]
    rw [he, measure_empty]
    rfl
  have hgood : ∀ᵐ p ∂P.joint, p ∉ P.badProd n D ε s := by
    filter_upwards [hfst] with p hp
    rintro ⟨l,_,hbad⟩
    have hp' : P.pOut l p ≤ M := by
      apply ENNReal.toReal_le_of_le_ofReal hM.le
      refine (measure_mono (subset_univ _)).trans ?_
      have hmeas : Measurable (PA p.1) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      change (P.σ p.1).map (PA p.1) univ ≤ ENNReal.ofReal M
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
      exact hp
    have ht := side_pos l
    have hq : P.q l p ≤ M*M*C^s * side l ^ s :=
      cube_growth H.s_nonneg (by positivity) hmass hg l p.2
    have hle := mul_le_mul hq hp' (show 0 ≤ P.pOut l p from ENNReal.toReal_nonneg)
      (by positivity)
    rw [mul_right_comm _ _ M] at hle
    exact hbad.not_ge (hle.trans (mul_le_mul_of_nonneg_right hn (by positivity)))
  have hz : P.joint (P.badProd n D ε s) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hgood
  rw [hz]
  exact zero_le

theorem Common.from_ratio (H : Common R j s B M) {x : ℝ} (h : RatioTail R x) :
    ProductTail R (s+x) := by
  intro D ε hD hε
  apply (h D (ε/2) hD (half_pos hε)).of_eventually
  have hM := H.pos
  let C := M * (Real.sqrt (max k m)+1)^s
  filter_upwards [absorb_constant (C := C) (a := -(ε/2)) (b := -ε) (by linarith)]
    with n hn P hP
  filter_upwards [(H.valid n P hP).f_bound H.s_nonneg hM.le] with p hp
  rintro ⟨l,hl,hbad⟩
  refine ⟨l,hl, lt_of_le_of_lt ?_ hbad⟩
  have hr := side_pos n
  have ht := side_pos l
  calc
    _ ≤ side n ^ (-(ε/2)) * side l ^ x * (C * side l ^ s) :=
      mul_le_mul_of_nonneg_left (hp l) (by positivity)
    _ = (C * side n ^ (-(ε/2))) * side l ^ (s+x) := by rw [Real.rpow_add ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

end NullSections
