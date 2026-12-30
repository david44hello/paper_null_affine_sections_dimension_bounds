-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LabelPull

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s : ℝ}

/-- Data to be supplied by the row change of variables and the three cell counts. -/
def LabelChange (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C η : ℝ, 0 < B → 0 < M → 1 ≤ C → 0 < η →
    ∃ M' C' b : ℝ, 0 < M' ∧ C ≤ C' ∧ 0 < b ∧ ∀ᶠ n in atTop,
      ∀ P : Chart k m, P.Valid j s B M → P.ξ = matrixLaw k m B →
        P.K ⊆ Metric.closedBall 0 B →
        ∀ {d : ℕ} (L : Labels k m d), L.Fits P n C B →
        ∃ Q : Fin d → Chart k m,
          L.Transport P Q ∧ (∀ i, Moving j s B M' C' n (Q i)) ∧
          P.mass ≤ ENNReal.ofReal M' ∧
          P.joint (L.distortions P Q n η) ≤ ENNReal.ofReal (side n ^ b)

theorem combine_losses {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (side n ^ b) + ENNReal.ofReal (side n ^ c) ≤ ENNReal.ofReal (side n ^ a) := by
  obtain ⟨a,ha,hlt⟩ := exists_between (lt_min hb hc)
  refine ⟨a,ha,?_⟩
  filter_upwards [absorb_constant (C := 2) (lt_min_iff.mp hlt).1,
    absorb_constant (C := 2) (lt_min_iff.mp hlt).2] with n hn hn'
  have hr := side_pos n
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Label estimate from the uniform comparison with loss ε/5 and the
three distortions. In particular the exponent of the volume factor is k−2. -/
theorem label_from_uniform (hk : 2 ≤ k) (h : UniformComparison k m j s)
    (hc : LabelChange k m j s) : LabelEstimate k m j s := by
  intro B M C ε hB hM hC hε
  have hη : 0 < ε/5 := by positivity
  obtain ⟨M',C',b,hM',hC',hb,hstep⟩ := hc B M C (ε/5) hB hM hC hη
  obtain ⟨c,hc',hcomp⟩ := h B M' C' 1 (ε/5) hB hM' (hC.trans hC') le_rfl hη
  obtain ⟨a,ha,hloss⟩ := combine_losses hb hc'
  refine ⟨a,ha,?_⟩
  filter_upwards [hstep,hcomp,hloss] with n hn hcmp hcost P hv hξ hK
  intro d L hf
  obtain ⟨Q,ht,hm,hmass,hd⟩ := hn P hv hξ hK L hf
  have hi : L.indexLaw univ ≤ ENNReal.ofReal (side n ^ (-C')) :=
    hf.index_mass.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) (neg_le_neg hC')))
  have hw := hcmp L.indexLaw Q hi hm (measurable_of_countable _) ((ht.mass hf).le.trans hmass)
  exact (Labels.transfer_failures hk (by linarith : 4*(ε/5) ≤ ε) hf ht).trans
    ((add_le_add hd hw).trans hcost)

end NullSections
