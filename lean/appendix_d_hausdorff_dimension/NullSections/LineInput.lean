-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.DeepBase
public import NullSections.TubeTransfer
public import NullSections.OrbitBall

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
variable {m k q : ℕ} {s z θ : ℝ}

abbrev FiberDir (m q : ℕ) := Gr (q+m) m

local instance fiberCountable (m q : ℕ) : SecondCountableTopology (FiberDir m q) :=
  (isometry_starProjection (n := q+m) (k := m)).isEmbedding.secondCountableTopology

/-- The geometric and energy conditions for the line reduction at one band.
The invariant marginal occurs before the change to the singular direction law.
The radius may be reduced to account for a spatial rescaling. -/
def LineInput {A Ω W : Type} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace W]
    {Q : Chart k m} (F : Resolution Q q) (P : DeepParams m q s z θ)
    (μ : Measure A) (ω : Measure W) (β : Kernel W (FiberDir m q))
    (N : ℕ) (C B L R H M U : ℝ) (n : ℕ) : Prop :=
  ∃ (t D : ℝ) (G : A → E (m+1) → ℝ≥0∞)
    (ν : Measure Ω) (π : Ω → W × FiberDir m q) (u : Ω → A × Tube.Direction (m+1))
    (S : W × FiberDir m q → ℝ),
    0 < t ∧ t ≤ side n ∧ 1 ≤ M ∧ s - ((m:ℝ)+1) - P.ε ≤ D * (m+1:ℝ) ∧
    Tube.BandBounds μ N B L R H t M s D G ∧
    Measurable u ∧ ν.map u = μ.prod (Tube.uniform (m+1)) ∧ Measurable π ∧
    ν.map π = ω.prod (grassmannian (q+m) m (Nat.le_add_left m q)) ∧
    Measurable S ∧ (∀ y, 0 ≤ S y) ∧
    (∀ᵐ v ∂ν, ENNReal.ofReal (S (π v)) ≤ Tube.lineMaximal (G (u v).1) (u v).2) ∧
    (∀ᵐ w ∂ω, ∀ x y, |S (w,x) - S (w,y)| ≤ C * M / t * dist x y) ∧
    Integrable (fun w ↦ F.size w n) F.law ∧
    (∫ w, F.size w n ∂F.law) ≤ |U| * ∫ y, S y ∂(ω ⊗ₘ β)

/-- The maximal estimate is applied only to invariant directions. The ball
loss is then paid once in the change to the singular first moment. -/
theorem fine_cost_of_line_input {A Ω W : Type} [MeasurableSpace A]
    [MeasurableSpace Ω] [MeasurableSpace W]
    (wave : Tube.WaveKakeya (m+1)) (hm : 1 ≤ m) (P : DeepParams m q s z θ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ω : Measure W) [IsFiniteMeasure ω]
    (β : Kernel W (FiberDir m q)) [IsFiniteKernel β]
    (N : ℕ) {C B L R H : ℝ} (hC : 0 ≤ C) (hB : 0 < B) (hL : 0 < L)
    (hR : 0 < R) (hH : 0 ≤ H)
    (hβ : ∀ᵐ w ∂ω, AllScaleBallBound (β w) ((m:ℝ)*q-θ) C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : Chart k m} (F : Resolution Q q) (M U : ℝ) (n : ℕ),
      LineInput (Ω := Ω) F P μ ω β N C B L R H M U n →
      Integrable (fun w ↦ F.size w n) F.law ∧
        (∫ w, F.size w n ∂F.law) ≤ |U| * (K * M * side n ^ P.kappa) := by
  obtain ⟨c,hc,hvol⟩ := grassmannian_closedBall_lower m q
  obtain ⟨_,K,hK,hstep⟩ := wave.deep_first_moment_decay (Ω := Ω) hm P hc hC hB hL hR hH N μ ω β
  refine ⟨K,hK,?_⟩
  intro Q F M U n hin
  obtain ⟨t,D,G,ν,π,u,S,ht,htn,hM,hD,hG,hu,hν,hπ,hπ',hS,hS₀,hdom,hrot,hint,hle⟩ := hin
  let α : Kernel W (FiberDir m q) :=
    Kernel.const W (grassmannian (q+m) m (Nat.le_add_left m q))
  have : IsFiniteKernel α := by unfold α; infer_instance
  have ht1 := htn.trans (side_le_one n)
  have hrad := Real.rpow_pos_of_pos ht (1 + P.lam)
  have hr1 := Real.rpow_le_one ht.le ht1 (by linarith [P.lam_pos] : 0 ≤ 1 + P.lam)
  have hmap : ν.map π = ω ⊗ₘ α := by
    rw [hπ']
    exact Measure.compProd_const.symm
  have hα : ∀ᵐ w ∂ω, ∀ x, ENNReal.ofReal (c * (t ^ (1+P.lam)) ^ ((m:ℝ)*q)) ≤
      α w (Metric.closedBall x (t ^ (1+P.lam))) := by
    refine ae_of_all _ fun w x ↦ ?_
    simpa only [α, Kernel.const_apply, Nat.cast_mul] using hvol x _ hrad hr1
  have hh := hstep α t M D ((m:ℝ)*q) ht ht1 hM hD G hG ν u hu hν π hπ hmap
    S hS hS₀ hdom hrot hα (hβ.mono fun _ hw ↦ hw _ hrad hr1)
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (hh.2.trans ?_) (abs_nonneg U))⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htn P.kappa_pos.le)
    (mul_nonneg hK.le (zero_le_one.trans hM))

end NullSections
