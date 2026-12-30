-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Hypotheses
public import NullSections.Derivative

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ}

/-- The spatial, individual and output masses as functions of dyadic level. -/
abbrev Profile := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

/-- The average, individual and output cell masses at a sample of one chart. -/
def chartMasses (R : Chart b m) (x : Sample b m) : Profile :=
  (fun i => R.q i x, fun i => R.f i x, fun i => R.pOut i x)

/-- The averaged, individual and output cell masses at a draw, with b free columns. -/
def frameMasses (P : Chart k m) (b : ℕ) (ω : Draw k m) : Profile :=
  (Qcell P ω b, Fcell P ω b, Pcell P ω)

/-- The properties that a quotient chart has for almost every choice of the discarded columns. It
is a valid chart with the matrix law and output exponent m - h. The individual ball exponent is
zero, so for the individual measures only the total mass is bounded. -/
def SliceLaw (R : Chart b m) (j : ℕ) (h : ℝ) : Prop :=
  ∃ B M : ℝ, 0 < B ∧ 0 < M ∧ R.Valid j 0 B M ∧ R.ξ = matrixLaw b m B ∧
    ∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) ((m:ℝ)-h) M

/-- A Borel condition on the three mass sequences that holds almost surely on every chart with
SliceLaw also holds almost surely at the draws of P. Proved in Disintegration.lean, theorem
slice_transfer, for P with Setup and 2 ≤ b < k. -/
def SliceTransfer (P : Chart k m) (b j : ℕ) (h : ℝ) : Prop :=
  ∀ A : Set Profile, MeasurableSet A →
    (∀ R : Chart b m, SliceLaw R j h → ∀ᵐ x ∂R.joint, chartMasses R x ∈ A) →
    ∀ᵐ ω ∂draws P, frameMasses P b ω ∈ A

/-- The mollified pairing of a fixed chart decays like a positive power of the side. The average
has extra exponent g, which must exceed j and h. The extra exponent p of the individual measures
only needs to be positive. Proved from FlagSource and EnergyModulus in Trace.lean, theorem
fixed_source_of_flags, for m ≥ 1, j ≥ 1 and h ≥ 0. -/
def FixedSource (b m j : ℕ) (h : ℝ) : Prop :=
  ∀ (R : Chart b m) (p g B M : ℝ), 0 < p → max (j:ℝ) h < g → 0 < B →
    Common (fun _ Q => Q = R) j ((m:ℝ)+p) B M → R.ξ = matrixLaw b m B →
    AllScaleBallBound R.avg ((m:ℝ)+g) M →
    (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) ((m:ℝ)-h) M) →
    DeepEstimate R

/-- The logarithmic exponent of a sequence of masses at level n. -/
def massRate (q : ℕ → ℝ) (n : ℕ) : ℝ := rate n (q n)

/-- The set where one measurable sequence is Above another is measurable. -/
theorem measurable_above {Ω : Type} [MeasurableSpace Ω] (x y : Ω → ℕ → ℝ)
    (hx : ∀ n, Measurable fun ω => x ω n) (hy : ∀ n, Measurable fun ω => y ω n) :
    MeasurableSet {ω | Above (x ω) (y ω)} := by
  have heq : {ω | Above (x ω) (y ω)} =
      ⋂ i : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {ω | y ω n - side i ≤ x ω n} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h i
      exact eventually_atTop.1 (h _ (side_pos i))
    · intro h ε hε
      obtain ⟨i,hi⟩ := (tendsto_side.eventually (gt_mem_nhds hε)).exists
      filter_upwards [eventually_atTop.2 (h i)] with n hn
      exact (sub_le_sub_left hi.le _).trans hn
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le ((hy n).sub measurable_const) (hx n)

/-- The exponent at level n of a measurable sequence of masses is measurable. -/
theorem measurable_rate {Ω : Type} [MeasurableSpace Ω] {q : Ω → ℕ → ℝ}
    (hq : Measurable q) (n : ℕ) : Measurable fun x => massRate (q x) n :=
  ((measurable_pi_apply n).comp hq).log.div_const _

end NullSections
