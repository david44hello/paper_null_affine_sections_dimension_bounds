-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FlagEnergy
public import NullSections.SliceSum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

/-- The marginal consequence used from *Null sections of compact sets by affine
planes*, equation (4.1). Directions use V, where E = Vᗮ.
Orthogonal complementation preserves the projection distance. The hypothesis is
on finite-energy measures on the Grassmannian, with no spatial samples. -/
def FlagSlicing (m k q : ℕ) (θ : ℝ) (hq : q ≤ k) : Prop :=
  let Wlaw := grassmannian (m+k) (m+q) (Nat.add_le_add_left hq m)
  ∀ μ : Measure (Gr (m+k) k), IsFiniteMeasure μ →
    (∫⁻ V, ∫⁻ U, edist V U ^ (-((m:ℝ)*k-θ)) ∂μ ∂μ) < ⊤ →
    ∃ (κ : ℕ → Kernel (Gr (m+k) (m+q)) (Gr (m+k) k)) (D : ℕ → ℝ),
      (∀ i, 0 < D i ∧
        ∀ᵐ W ∂Wlaw, κ i W univ ≤ ENNReal.ofReal (D i) ∧
          AllScaleBallBound (κ i W) ((m:ℝ)*q-θ) (D i) ∧
          ∀ᵐ (V : Gr (m+k) k) ∂κ i W, V.1.orthogonal ≤ W.1) ∧
      Measure.sum (fun i ↦ Wlaw.bind (κ i)) = μ

theorem FlagSlicing.disintegrate {m k q : ℕ} {θ : ℝ} {hq : q ≤ k}
    (h : FlagSlicing m k q θ hq) (hm : 1 ≤ m) (ht : θ < k) :
    FlagDisintegration k m q θ hq := by
  intro P _ hgr
  apply flagPieces_of_bounded_pieces P hgr
  intro ξ hfin _ hle hbounded
  obtain ⟨S,hS,hξ⟩ := hbounded
  obtain ⟨u,D,hu,hD,hg⟩ := hgr
  have hd : 0 < (m:ℝ)*k - θ := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [show (0:ℝ) ≤ k by positivity]
  have he := graph_energy ξ hd hu hD (hg.of_le hle) S hS hξ
  exact h (ξ.map graphSubspace) inferInstance he

theorem FlagSlicing.select {m k q j : ℕ} {θ s : ℝ} {hq : q ≤ k}
    (h : FlagSlicing m k q θ hq) (hm : 1 ≤ m) (ht : θ < k) :
    SliceSelection k m j q s θ hq :=
  sliceSelection_of_flagDisintegration (h.disintegrate hm ht)

end NullSections
