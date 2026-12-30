-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Borel
public import NullSections.Kernel
public import NullSections.Frames
public import NullSections.CellPairs
public import NullSections.HyperMeasure

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b : ℕ} {B M R : ℝ} {P : Chart k m}

/-- The conditional cell mass is measurable jointly in the frame and the sample. -/
theorem measurable_hyperMass (P : Chart k m) (n : ℕ) :
    Measurable (fun p : Ortho k × Sample k m => hyperMass P p.1 n p.2) :=
  measurable_hyperMass_joint P n

private lemma pl_secondCountable (k : ℕ) : SecondCountableTopology (Ortho k) :=
  inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})

private lemma pl_matSecondCountable (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

attribute [local instance] pl_secondCountable pl_matSecondCountable

private lemma pl_proj {X : Type} [TopologicalSpace X] (hb : b ≤ k) {U : X → Ortho k}
    {A : X → Mat k m} {x : X → Z k m} (hU : Continuous U) (hA : Continuous A) (hx : Continuous x) :
    Continuous fun t => proj hb (A t) (U t) (x t) := by
  have h := (continuous_proj_joint (m := m) hb).comp ((hU.prodMk hA).prodMk hx)
  exact h

private lemma pl_projm {X : Type} [MeasurableSpace X] (hb : b ≤ k) {U : X → Ortho k}
    {A : X → Mat k m} {x : X → Z k m} (hU : Measurable U) (hA : Measurable A) (hx : Measurable x) :
    Measurable fun t => proj hb (A t) (U t) (x t) := by
  have h := (measurable_proj_joint (m := m) hb).comp ((hU.prodMk hA).prodMk hx)
  exact h

private lemma pl_hyper {X : Type} [MeasurableSpace X] (P : Chart k m) (n : ℕ) {V : X → Ortho k}
    {A : X → Mat k m} {x : X → Z k m} (hV : Measurable V) (hA : Measurable A) (hx : Measurable x) :
    Measurable fun t => hyperMass P (V t) n (A t, x t) := by
  have h := (measurable_hyperMass P n).comp (hV.prodMk (hA.prodMk hx))
  exact h

private lemma pl_kernel {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (σ : ProbabilityTheory.Kernel A Y) [ProbabilityTheory.IsSFiniteKernel σ] {c : X → A}
    (hc : Measurable c) {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable fun x => σ (c x) (Prod.mk x ⁻¹' S) :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := σ.comap c hc) hS

/-- The mass of the tube through the sample, as a function of the frame and the sample. -/
private def tubeMass (P : Chart k m) (hb : b ≤ k) (ρ : ℝ) (w : Ortho k × Sample k m) : ℝ≥0∞ :=
  P.σ w.2.1 {y | dist (proj hb w.2.1 w.1 y) (proj hb w.2.1 w.1 w.2.2) ≤ ρ}

private lemma tubeMass_measurable (P : Chart k m) (hb : b ≤ k) (ρ : ℝ) :
    Measurable (tubeMass P hb ρ) := by
  have hS : MeasurableSet {z : (Ortho k × Sample k m) × Z k m |
      dist (proj hb z.1.2.1 z.1.1 z.2) (proj hb z.1.2.1 z.1.1 z.1.2.2) ≤ ρ} := by
    have h1 : Continuous fun z : (Ortho k × Sample k m) × Z k m => proj hb z.1.2.1 z.1.1 z.2 :=
      pl_proj hb continuous_fst.fst continuous_fst.snd.fst continuous_snd
    have h2 : Continuous fun z : (Ortho k × Sample k m) × Z k m => proj hb z.1.2.1 z.1.1 z.1.2.2 :=
      pl_proj hb continuous_fst.fst continuous_fst.snd.fst continuous_fst.snd.snd
    exact (isClosed_le (h1.dist h2) continuous_const).measurableSet
  have hA : Measurable fun w : Ortho k × Sample k m => w.2.1 := measurable_snd.fst
  exact pl_kernel P.σ hA hS

private lemma pl_tube {X : Type} [MeasurableSpace X] (P : Chart k m) (hb : b ≤ k) (ρ : ℝ)
    {V : X → Ortho k} {A : X → Mat k m} {x : X → Z k m} (hV : Measurable V) (hA : Measurable A)
    (hx : Measurable x) : Measurable fun t => tubeMass P hb ρ (V t, (A t, x t)) := by
  have h := (tubeMass_measurable P hb ρ).comp (hV.prodMk (hA.prodMk hx))
  exact h

/-- Tuples of frames which are transverse to every displacement. -/
private def transSet (hk : 1 ≤ k) (δ : ℝ) : Set (Fin k → Ortho k) :=
  {V | ∀ h : E k, ∃ i, δ*‖h‖ ≤ |inner ℝ (normal hk (V i)) h|}

private lemma transSet_measurable (hk : 1 ≤ k) (δ : ℝ) : MeasurableSet (transSet hk δ) := by
  have h : IsClosed (transSet hk δ) := by
    rw [transSet, ofPred_forall]
    refine isClosed_iInter fun h => ?_
    rw [ofPred_exists]
    refine isClosed_iUnion_of_finite fun i => isClosed_le continuous_const ?_
    exact ((((continuous_normal hk).comp (continuous_apply i)).inner continuous_const)).abs
  exact h.measurableSet

private abbrev PairParam (k m : ℕ) := Mat k m × ((Fin k → Ortho k) × Ortho k)

/-- Samples and parameters which pass all tests. -/
private def goodPairs (P : Chart k m) (hk : 1 ≤ k) (hb : b ≤ k) (a e δ ρ : ℝ) (n : ℕ) :
    Set (PairParam k m × Z k m) :=
  {z | (∀ i, ENNReal.ofReal a ≤ hyperMass P (z.1.2.1 i) n (z.1.1, z.2)) ∧
    z.1.2.1 ∈ transSet hk δ ∧ ENNReal.ofReal e ≤ tubeMass P hb ρ (z.1.2.2, (z.1.1, z.2))}

private lemma goodPairs_measurable (P : Chart k m) (hk : 1 ≤ k) (hb : b ≤ k) (a e δ ρ : ℝ) (n : ℕ) :
    MeasurableSet (goodPairs P hk hb a e δ ρ n) := by
  have h1 : MeasurableSet {z : PairParam k m × Z k m |
      ∀ i, ENNReal.ofReal a ≤ hyperMass P (z.1.2.1 i) n (z.1.1, z.2)} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
    exact pl_hyper P n ((measurable_pi_apply i).comp measurable_fst.snd.fst) measurable_fst.fst
      measurable_snd
  have h2 : MeasurableSet {z : PairParam k m × Z k m | z.1.2.1 ∈ transSet hk δ} :=
    measurable_fst.snd.fst (transSet_measurable hk δ)
  have h3 : MeasurableSet {z : PairParam k m × Z k m |
      ENNReal.ofReal e ≤ tubeMass P hb ρ (z.1.2.2, (z.1.1, z.2))} :=
    measurableSet_le measurable_const (pl_tube P hb ρ measurable_fst.snd.snd measurable_fst.fst
      measurable_snd)
  exact h1.inter (h2.inter h3)

private def pairLaw (P : Chart k m) : Measure (PairParam k m) :=
  P.ξ.prod ((Measure.pi fun _ : Fin k => frameLaw k).prod (frameLaw k))

private instance (P : Chart k m) : IsFiniteMeasure (pairLaw P) := by
  unfold pairLaw; infer_instance

private lemma pairLaw_univ (P : Chart k m) : pairLaw P univ = P.ξ univ := by
  rw [pairLaw, ← univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := (Measure.pi fun _ : Fin k => frameLaw k).prod (frameLaw k)), mul_one]

/-- The weight of the good samples from below. -/
private lemma good_weight (P : Chart k m) (hk : 1 ≤ k) (hb : b ≤ k) {a e t c₀ ρ : ℝ} (n : ℕ)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hframes : ∀ W : Set (Ortho k), MeasurableSet W → ENNReal.ofReal t ≤ frameLaw k W →
      ENNReal.ofReal ((t/2)^k) ≤ Measure.pi (fun _ : Fin k => frameLaw k)
        {V | (∀ i, V i ∈ W) ∧ ∀ h : E k, ∃ i, c₀*t^k*‖h‖ ≤ |inner ℝ (normal hk (V i)) h|})
    (h : ENNReal.ofReal t ≤ P.joint {x |
        ENNReal.ofReal t ≤ frameLaw k {V | ENNReal.ofReal a ≤ hyperMass P V n x} ∧
        1/2 ≤ frameLaw k {V | ENNReal.ofReal e ≤ tubeMass P hb ρ (V, x)}}) :
    ENNReal.ofReal ((t/2)^k) * (1/2) * ENNReal.ofReal t ≤
      ∫⁻ ω, P.σ ω.1 {x | (ω,x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} ∂pairLaw P := by
  set S₀ : Set (Sample k m) := {x |
        ENNReal.ofReal t ≤ frameLaw k {V | ENNReal.ofReal a ≤ hyperMass P V n x} ∧
        1/2 ≤ frameLaw k {V | ENNReal.ofReal e ≤ tubeMass P hb ρ (V, x)}} with hS₀
  have hm1 : MeasurableSet {p : Ortho k × Sample k m | ENNReal.ofReal a ≤ hyperMass P p.1 n p.2} :=
    measurableSet_le measurable_const (measurable_hyperMass P n)
  have hm2 : MeasurableSet {p : Ortho k × Sample k m | ENNReal.ofReal e ≤ tubeMass P hb ρ p} :=
    measurableSet_le measurable_const (tubeMass_measurable P hb ρ)
  have hSm : MeasurableSet S₀ :=
    (measurableSet_le measurable_const (measurable_measure_prodMk_right hm1)).inter
      (measurableSet_le measurable_const (measurable_measure_prodMk_right hm2))
  have hG := goodPairs_measurable P hk hb a e (c₀*t^k) ρ n
  let ρ₂ := (Measure.pi fun _ : Fin k => frameLaw k).prod (frameLaw k)
  have hmeas : Measurable fun ω : PairParam k m =>
      P.σ ω.1 {x | (ω,x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} :=
    pl_kernel P.σ measurable_fst hG
  rw [pairLaw, lintegral_prod _ hmeas.aemeasurable]
  have hjoint : P.joint S₀ = ∫⁻ A, P.σ A (Prod.mk A ⁻¹' S₀) ∂P.ξ :=
    jointSpatialMeasure_apply P.ξ P.σ hSm
  rw [hjoint] at h
  refine (mul_le_mul_of_nonneg_left h zero_le).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun A => ?_
  -- exchange the sample and the parameters at a fixed matrix
  have hGA : MeasurableSet {z : ((Fin k → Ortho k) × Ortho k) × Z k m |
      ((A, z.1), z.2) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hG
  have hswap : ∫⁻ p, P.σ A {x | ((A,p),x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} ∂ρ₂ =
      ∫⁻ x, ρ₂ {p | ((A,p),x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} ∂P.σ A :=
    (Measure.prod_apply (μ := ρ₂) (ν := P.σ A) hGA).symm.trans (Measure.prod_apply_symm hGA)
  change _ ≤ ∫⁻ p, P.σ A {x | ((A,p),x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} ∂ρ₂
  rw [hswap, ← setLIntegral_const]
  refine (setLIntegral_mono' (measurable_prodMk_left hSm) fun x hx => ?_).trans
    (setLIntegral_le_lintegral _ _)
  obtain ⟨hx1, hx2⟩ := hx
  have hW : MeasurableSet {V : Ortho k | ENNReal.ofReal a ≤ hyperMass P V n (A,x)} :=
    measurable_prodMk_right hm1
  have h1 := hframes _ hW hx1
  have hrect : {p : (Fin k → Ortho k) × Ortho k |
      ((A,p),x) ∈ goodPairs P hk hb a e (c₀*t^k) ρ n} =
      {V : Fin k → Ortho k | (∀ i, V i ∈ {V : Ortho k | ENNReal.ofReal a ≤ hyperMass P V n (A,x)}) ∧
        ∀ h : E k, ∃ i, c₀*t^k*‖h‖ ≤ |inner ℝ (normal hk (V i)) h|} ×ˢ
      {V : Ortho k | ENNReal.ofReal e ≤ tubeMass P hb ρ (V, (A,x))} := by
    ext p
    simp only [goodPairs, transSet, mem_setOf_eq, mem_prod]
    tauto
  rw [hrect, Measure.prod_prod]
  exact mul_le_mul' h1 hx2

/-- The marginal used for the i-th normal. -/
private lemma pairLaw_marginal (P : Chart k m) (i : Fin k) :
    MeasurePreserving (fun ω : PairParam k m => (ω.2.1 i, (ω.2.2, ω.1))) (pairLaw P)
      ((frameLaw k).prod ((frameLaw k).prod P.ξ)) := by
  have h1 : MeasurePreserving Prod.swap (pairLaw P)
      (((Measure.pi fun _ : Fin k => frameLaw k).prod (frameLaw k)).prod P.ξ) :=
    Measure.measurePreserving_swap
  have h2 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin k => frameLaw k) (frameLaw k) P.ξ
  have h3 : MeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin k => frameLaw k)
      (frameLaw k) := measurePreserving_eval _ i
  have h4 := h3.prod (MeasurePreserving.id ((frameLaw k).prod P.ξ))
  exact h4.comp (h2.comp h1)

/-- Drawing k independent normals and applying Cauchy--Schwarz in the quotient cells
bounds the cost of transverse pairs from below. -/
theorem pair_lower (hk : 1 ≤ k) (hb : b ≤ k) (hM : 0 < M) (hR : 0 < R)
    (hbd : ∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (n : ℕ) (a t e : ℝ), 0 < a → 0 < t → t ≤ 1 → 0 < e →
      ENNReal.ofReal t ≤ P.joint {x |
        ENNReal.ofReal t ≤ frameLaw k {V | ENNReal.ofReal a ≤ hyperMass P V n x} ∧
        1/2 ≤ frameLaw k {V | ENNReal.ofReal e ≤
          P.σ x.1 {y | dist (proj hb x.1 V y) (proj hb x.1 V x.2) ≤ R*side n}}} →
      ENNReal.ofReal (c*t^(2*(k+1))*e) ≤
        pairCost P hb hk a (c*t^k) (Real.sqrt (max b m)+1) n := by
  obtain ⟨c₀, hc₀, hframes⟩ := transverse_frames k hk
  obtain ⟨C₁, hC₁, hcells⟩ := tube_cell_count k m b hb R hR
  let X := (P.ξ univ).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let Y := C₁*M*(X+1)*k
  have hY : 0 < Y := by positivity
  let c := min 1 (min c₀ (1/(4^(k+1)*Y)))
  have hc : 0 < c := lt_min one_pos (lt_min hc₀ (by positivity))
  refine ⟨c, hc, min_le_left _ _, fun n a t e ha ht ht1 he h => ?_⟩
  let ρ := R*side n
  let R₁ := Real.sqrt (max b m)+1
  let δ₀ := c₀*t^k
  let G := goodPairs P hk hb a e δ₀ ρ n
  have hG : MeasurableSet G := goodPairs_measurable P hk hb a e δ₀ ρ n
  have hlow := good_weight P hk hb (a := a) (e := e) (ρ := ρ) n ht ht1
    (fun W hW hWt => hframes t W ht ht1 hW hWt) h
  let κ : ProbabilityTheory.Kernel (PairParam k m) (Z k m) := P.σ.comap _ measurable_fst
  let q : PairParam k m → Z k m → (Fin b → ℤ) × (Fin m → ℤ) := fun ω x =>
    spatialCell n (proj hb ω.1 ω.2.2 x)
  have hq : Measurable (Function.uncurry q) :=
    (measurable_spatialCell n).comp
      (pl_projm hb measurable_fst.snd.snd measurable_fst.fst measurable_snd)
  have hbd' : ∀ᵐ ω ∂pairLaw P, P.σ ω.1 univ ≤ ENNReal.ofReal M :=
    (Measure.quasiMeasurePreserving_fst (μ := P.ξ)).ae hbd
  have hcount : ∀ᵐ ω ∂pairLaw P, {i | ∃ x, (ω,x) ∈ G ∧ q ω x = i}.Finite ∧
      ({i | ∃ x, (ω,x) ∈ G ∧ q ω x = i}.ncard : ℝ) ≤ C₁*M/e := by
    filter_upwards [hbd'] with ω hω
    obtain ⟨h1, h2⟩ := hcells (P.σ ω.1) M e ω.1 ω.2.2 n hM.le he hω
    have hsub : {i | ∃ x, (ω,x) ∈ G ∧ q ω x = i} ⊆ {i | ∃ x, spatialCell n (proj hb ω.1 ω.2.2 x) = i ∧
        ENNReal.ofReal e ≤ P.σ ω.1 {y | dist (proj hb ω.1 ω.2.2 y) (proj hb ω.1 ω.2.2 x) ≤ R*side n}} := by
      rintro i ⟨x, hx, hi⟩
      exact ⟨x, hi, hx.2.2⟩
    exact ⟨h1.subset hsub, (Nat.cast_le.mpr (ncard_le_ncard hsub h1)).trans h2⟩
  have hCS := quotient_pairs (pairLaw P) κ q hq G hG (C₁*M/e) (by positivity) hcount
  -- one normal is transverse to each pair
  let D : Ortho k × (Ortho k × Mat k m) → Set (Z k m × Z k m) := fun w =>
    {p | ENNReal.ofReal a ≤ hyperMass P w.1 n (w.2.2,p.1) ∧
      ENNReal.ofReal a ≤ hyperMass P w.1 n (w.2.2,p.2) ∧
      dist (proj hb w.2.2 w.2.1 p.1) (proj hb w.2.2 w.2.1 p.2) ≤ R₁*side n ∧
      δ₀*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk w.1) (p.2.1-p.1.1)|}
  have hDm : MeasurableSet {z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) | z.2 ∈ D z.1} := by
    have d1 : Measurable fun z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) =>
        hyperMass P z.1.1 n (z.1.2.2, z.2.1) :=
      pl_hyper P n measurable_fst.fst measurable_fst.snd.snd measurable_snd.fst
    have d2 : Measurable fun z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) =>
        hyperMass P z.1.1 n (z.1.2.2, z.2.2) :=
      pl_hyper P n measurable_fst.fst measurable_fst.snd.snd measurable_snd.snd
    have p1 : Continuous fun z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) =>
        proj hb z.1.2.2 z.1.2.1 z.2.1 :=
      pl_proj hb continuous_fst.snd.fst continuous_fst.snd.snd continuous_snd.fst
    have p2 : Continuous fun z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) =>
        proj hb z.1.2.2 z.1.2.1 z.2.2 :=
      pl_proj hb continuous_fst.snd.fst continuous_fst.snd.snd continuous_snd.snd
    have dh : Continuous fun z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) =>
        z.2.2.1 - z.2.1.1 := continuous_snd.snd.fst.sub continuous_snd.fst.fst
    have e1 : MeasurableSet {z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) |
        ENNReal.ofReal a ≤ hyperMass P z.1.1 n (z.1.2.2, z.2.1)} :=
      measurableSet_le measurable_const d1
    have e2 : MeasurableSet {z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) |
        ENNReal.ofReal a ≤ hyperMass P z.1.1 n (z.1.2.2, z.2.2)} :=
      measurableSet_le measurable_const d2
    have e3 : MeasurableSet {z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) |
        dist (proj hb z.1.2.2 z.1.2.1 z.2.1) (proj hb z.1.2.2 z.1.2.1 z.2.2) ≤ R₁*side n} :=
      (isClosed_le (p1.dist p2) continuous_const).measurableSet
    have e4 : MeasurableSet {z : (Ortho k × (Ortho k × Mat k m)) × (Z k m × Z k m) |
        δ₀*‖z.2.2.1-z.2.1.1‖ ≤ |inner ℝ (normal hk z.1.1) (z.2.2.1-z.2.1.1)|} :=
      (isClosed_le (continuous_const.mul dh.norm)
        (((continuous_normal hk).comp continuous_fst.fst).inner dh).abs).measurableSet
    exact e1.inter (e2.inter (e3.inter e4))
  let F : Ortho k × (Ortho k × Mat k m) → ℝ≥0∞ := fun w => ((P.σ w.2.2).prod (P.σ w.2.2)) (D w)
  have hF : Measurable F := by
    let κ₂ : ProbabilityTheory.Kernel (Ortho k × (Ortho k × Mat k m)) (Z k m × Z k m) :=
      (P.σ.prod P.σ).comap (fun w => w.2.2) measurable_snd.snd
    have h1 : Measurable fun w => κ₂ w (Prod.mk w ⁻¹' {z | z.2 ∈ D z.1}) :=
      ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ₂) hDm
    have h2 : F = fun w => κ₂ w (Prod.mk w ⁻¹' {z | z.2 ∈ D z.1}) := by
      funext w
      change _ = (P.σ.prod P.σ) w.2.2 (D w)
      rw [ProbabilityTheory.Kernel.prod_apply]
    rw [h2]
    exact h1
  have hcost : ∫⁻ w, F w ∂(frameLaw k).prod ((frameLaw k).prod P.ξ) =
      pairCost P hb hk a δ₀ R₁ n := by
    rw [lintegral_prod _ hF.aemeasurable]
    refine lintegral_congr fun V => ?_
    exact lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  have hpairs : ∫⁻ ω, ((κ ω).prod (κ ω)) {p | (ω,p.1) ∈ G ∧ (ω,p.2) ∈ G ∧ q ω p.1 = q ω p.2}
      ∂pairLaw P ≤ (k:ℝ≥0∞) * pairCost P hb hk a δ₀ R₁ n := by
    calc _ ≤ ∫⁻ ω, ∑ i : Fin k, F (ω.2.1 i, (ω.2.2, ω.1)) ∂pairLaw P := by
          refine lintegral_mono fun ω => ?_
          refine (measure_mono (t := ⋃ i : Fin k, D (ω.2.1 i, (ω.2.2, ω.1))) ?_).trans
            (measure_iUnion_fintype_le _ _)
          rintro p ⟨h1, h2, h3⟩
          obtain ⟨i, hi⟩ := h1.2.1 (p.2.1-p.1.1)
          refine mem_iUnion.mpr ⟨i, h1.1 i, h2.1 i, ?_, hi⟩
          have hcell : proj hb ω.1 ω.2.2 p.1 ∈
              spatialCube n (spatialCell n (proj hb ω.1 ω.2.2 p.2)) := h3
          refine (spatialCube_dist_le hcell rfl).trans ?_
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (side_pos n).le
      _ = ∑ i : Fin k, ∫⁻ ω, F (ω.2.1 i, (ω.2.2, ω.1)) ∂pairLaw P :=
          lintegral_finsetSum _ fun i _ => hF.comp (pairLaw_marginal P i).measurable
      _ = ∑ _i : Fin k, pairCost P hb hk a δ₀ R₁ n := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcost]
          exact (pairLaw_marginal P i).lintegral_comp hF
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- a smaller transversality constant allows more pairs
  have hmono : pairCost P hb hk a δ₀ R₁ n ≤ pairCost P hb hk a (c*t^k) R₁ n := by
    refine lintegral_mono fun V => lintegral_mono fun U => lintegral_mono fun A => measure_mono ?_
    rintro p ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, le_trans ?_ h4⟩
    have hcc : c ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) (norm_nonneg _)
  set Q := pairCost P hb hk a (c*t^k) R₁ n with hQ
  have hξX : pairLaw P univ ≤ ENNReal.ofReal (X+1) := by
    rw [pairLaw_univ, ← ENNReal.ofReal_toReal (measure_ne_top P.ξ univ)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hhalf : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hmain : ENNReal.ofReal (t^(2*(k+1))/4^(k+1)) ≤ ENNReal.ofReal (Y/e) * Q := by
    have h1 : ENNReal.ofReal (t^(2*(k+1))/4^(k+1)) =
        (ENNReal.ofReal ((t/2)^k) * (1/2) * ENNReal.ofReal t)^2 := by
      rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      have h4 : (4:ℝ)^(k+1) = (2^k)^2*4 := by rw [pow_succ, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [h4, div_pow]
      field_simp
      ring
    rw [h1]
    calc _ ≤ (∫⁻ ω, κ ω {x | (ω,x) ∈ G} ∂pairLaw P)^2 := pow_le_pow_left₀ zero_le hlow 2
      _ ≤ _ := hCS
      _ ≤ ENNReal.ofReal (C₁*M/e) * ENNReal.ofReal (X+1) * ((k:ℝ≥0∞) * Q) := by
          gcongr
          exact hpairs.trans (mul_le_mul_of_nonneg_left hmono zero_le)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          simp only [Y]
          ring
  have hcY : c ≤ 1/(4^(k+1)*Y) := (min_le_right _ _).trans (min_le_right _ _)
  calc ENNReal.ofReal (c*t^(2*(k+1))*e)
      ≤ ENNReal.ofReal (e/Y * (t^(2*(k+1))/4^(k+1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : c*(t^(2*(k+1))*e) ≤ 1/(4^(k+1)*Y)*(t^(2*(k+1))*e) :=
          mul_le_mul_of_nonneg_right hcY (by positivity)
        have h2 : 1/(4^(k+1)*Y)*(t^(2*(k+1))*e) = e/Y * (t^(2*(k+1))/4^(k+1)) := by field_simp
        linarith
    _ = ENNReal.ofReal (e/Y) * ENNReal.ofReal (t^(2*(k+1))/4^(k+1)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (e/Y) * (ENNReal.ofReal (Y/e) * Q) := by gcongr
    _ = Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : e/Y*(Y/e) = 1 := by field_simp
        rw [this, ENNReal.ofReal_one, one_mul]

end NullSections
