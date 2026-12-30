-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.UniformBoxes
public import NullSections.GaugeSum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction

variable {k m j d : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u Y : ℕ → ℝ}

theorem measurable_boxSup (Q : Chart k m) (w : Weight k m) (Y : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Measurable (boxSup Q w.val 0 Y L u n) :=
  Q.measurable_localTraceBand_sup_sq (weight_integrable Q w) 0 Y L u n

theorem boxSup_nonneg (Q : Chart k m) (w : Weight k m) (Y : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    0 ≤ boxSup Q w.val 0 Y L u n p :=
  Real.iSup_nonneg fun _ ↦ sq_nonneg _

/-- The weighted trace of every order below the critical exponent has
uniformly subpower second moment, for every time in the heat window. -/
theorem Setting.slow_trace (H : Setting R j s B M θ z) (hu : Window r d u)
    (L : List (Fin m)) (hl : (L.length : ℝ) < (z-θ)/2-m) :
    MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) (trace r u L) := by
  obtain ⟨Y,hY,hs⟩ := H.radius r
  obtain ⟨b,hb,hb'⟩ := exists_between (sub_pos.mpr hl)
  refine MaxRank.SlowSquare.of_hasSum
    (f := fun i (w : Weight k m) n ↦ boxSup (r.Q i) w.val 0 (Y i) L (u i) n)
    (g := fun i (w : Weight k m) n p ↦ (r.Q i).traceBand w.val L (u i) n p.1 p.2)
    r.tendsto_level hb' (fun i w n ↦ measurable_boxSup _ w _ _ _ n)
    (fun i w n p ↦ boxSup_nonneg _ w _ _ _ n p)
    (H.uniform_boxes hu L hY hs) hb
    (fun i w ↦ (r.Q i).measurable_weightedTrace (weight_integrable _ w) _ _)
    (fun i w p ↦ (r.Q i).hasSum_traceBand (weight_integrable _ w) L (hu.pos i) _ _) ?_
  filter_upwards [hs] with i hi w n p
  exact (r.Q i).traceBand_sq_le_localTraceBand_sup_sq (weight_integrable _ w)
    0 (zero_lt_one.trans_le hi.1) L (u i) n p

/-- Above any strictly smaller exponent the same function of the test
point controls every band and every point in its box. -/
theorem Setting.box_bound (H : Setting R j s B M θ z) (hu : Window r d u)
    (hY : Slow r.level Y)
    (hs : ∀ᶠ i in atTop, 1 ≤ Y i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (Y i))
    (L : List (Fin m)) {b : ℝ} (hb : b < (z-θ)/2-m-L.length) :
    ∃ G : ℕ → Weight k m → Tests k m → ℝ,
      (∀ i w, Measurable (G i w)) ∧ (∀ i w x, 0 ≤ G i w x) ∧
      MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) G ∧
      ∀ᶠ i in atTop, ∀ w x A, A < (side (r.level i))⁻¹ → G i w x ≤ A →
        ∀ n, ∀ y ∈ LocalTrace.testBox (Y i) n x,
          |(r.Q i).traceBand w.val L (u i) n y.1 y.2| ≤ A * side n ^ b := by
  obtain ⟨G,hm,h0,hG,hbnd⟩ := exists_gauge_of_lintegral
    (f := fun i (w : Weight k m) n ↦ boxSup (r.Q i) w.val 0 (Y i) L (u i) n)
    r.tendsto_level hb (fun i w n ↦ measurable_boxSup _ w _ _ _ n)
    (fun i w n p ↦ boxSup_nonneg _ w _ _ _ n p) (H.uniform_boxes hu L hY hs)
  refine ⟨G,hm,h0,hG,?_⟩
  filter_upwards [hs] with i hi w x A ha hx n y hy
  have hle := sq_le_boxSup_zero (weight_integrable (r.Q i) w) (zero_lt_one.trans_le hi.1)
    L (u i) n hy
  have ht := Real.rpow_nonneg (side_pos n).le b
  exact (le_of_sq_le_sq (hle.trans (hbnd i w x (hx.trans_lt ha) n))
    (mul_nonneg (h0 i w x) ht)).trans (mul_le_mul_of_nonneg_right hx ht)

end TraceInduction

end NullSections
