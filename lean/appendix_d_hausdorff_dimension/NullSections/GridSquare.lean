-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.TestSquares
public import NullSections.ThinSets
public import NullSections.BoxCover
public import NullSections.RankEstimate

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Square estimates over a grid of horizontal cells -/

open MinorCount

variable {k m : ℕ} {B M : ℝ}

/-- Sum the bounds against disjoint source fibers, paying the chart mass only once. -/
private theorem grid_sum_sq (Q : Chart k m) (S : Set (Tests k m)) {Y R : ℝ}
    (g : PlaneGrid (Metric.closedBall (0 : E k) Y) Y R) (f : E k → Tests k m → ℝ)
    (hf : ∀ q, Measurable (f q)) (a : ℝ≥0∞)
    (h : ∀ q ∈ g.centers, (∫⁻ p in S, ENNReal.ofReal (f q p ^ 2) ∂Q.tests) ≤
      a * Q.avg (Prod.fst ⁻¹' g.cell q)) :
    (∫⁻ p in S, ENNReal.ofReal (∑ q ∈ g.centers, f q p ^ 2) ∂Q.tests) ≤
      a * Q.avg univ := by
  let T (q : E k) : Set (Z k m) := Prod.fst ⁻¹' g.cell q
  have hT (q) (_ : q ∈ g.centers) : MeasurableSet (T q) :=
    measurable_fst (g.measurableSet_cell q)
  have hd : (g.centers : Set (E k)).PairwiseDisjoint T := by
    intro q _ r _ hqr
    exact Set.disjoint_left.mpr fun _ hq hr ↦ Set.disjoint_left.mp (g.cell_disjoint hqr) hq hr
  calc
    _ = ∑ q ∈ g.centers, ∫⁻ p in S, ENNReal.ofReal (f q p ^ 2) ∂Q.tests := by
      simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact lintegral_finsetSum _ (f := fun q p ↦ ENNReal.ofReal (f q p ^ 2))
        (fun q _ ↦ ((hf q).pow_const 2).ennreal_ofReal)
    _ ≤ ∑ q ∈ g.centers, a * Q.avg (T q) := Finset.sum_le_sum h
    _ = a * Q.avg (⋃ q ∈ g.centers, T q) := by
      rw [measure_biUnion_finset hd hT, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (measure_mono (subset_univ _)) _

/-- At each scale, sum the squared traces for all cells and a fixed coordinate word.
The expansion gives the factor `R ^ h` when the error bound `H` is at most `side n`.
At finer scales the whole horizontal ball supplies a common unsheared box. -/
theorem grid_square (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B) (hM : 0 < M)
    (θ z : ℝ) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (u A N D : ℝ),
      (hu : 0 ≤ u) → (hA : 1 ≤ A) → (hNM : N ≤ M) →
      (hscale : ScaleBound Q θ D (side n) N) → (hQ : Q.avg univ ≤ ENNReal.ofReal (M * M)) →
      (hheat : Real.exp (-u / (8 * side n ^ 2)) ^ 2 * Q.avgBallSup n * N ≤ A * side n ^ z) →
      ∀ (h : ℕ) (P : Retained k m h) (σ : Fin (h + 1) ≃ P.Selected)
        (S : Set (Tests k m)) (E' ε β Y R H : ℝ),
      MeasurableSet S → (∀ p ∈ S, p.1 ∈ matBox k m B) → 1 ≤ Y →
      S ⊆ Metric.closedBall 0 Y → P.Expansion σ S E' ε β → ε ≤ H → side n ≤ R → R ≤ 1 →
      ∀ (g : PlaneGrid (Metric.closedBall (0 : E k) Y) Y R) (w : TraceInduction.Weight k m)
        (l : ℕ) (γ : Fin l → Fin k),
      (∫⁻ p in S, ENNReal.ofReal (∑ q ∈ g.centers,
        (Q.traceBand (NormalMoments.weight g Prod.fst w.val q γ) L u n p.1 p.2) ^ 2) ∂Q.tests) ≤
        ENNReal.ofReal (C * D * A * (Y ^ (m * k) +
          (P.coverCost Y β (3 ^ P.entries.card) (3 + k * Y) * E' ^ Retained.coverDegree k m β)) *
          (if H ≤ side n then R ^ h else 1) * side n ^ (2 * ((z - θ) / 2 - m - L.length))) := by
  obtain ⟨C, hC, htest⟩ := test_square hk hm hB hM θ z L
  have hout := outputCoverCost_pos m
  refine ⟨C * outputCoverCost m * (M * M), by positivity, ?_⟩
  intro Q n u A N D hu hA hNM hscale hQ hheat h P σ S E' ε β Y R H
    hS hmat hY hSY e hε htR hR₁ g w l γ
  have ht := hscale.pos
  have hN := hscale.output_nonneg
  have hD := hscale.direction_nonneg
  have hR := g.radius_pos
  have hY₀ := zero_lt_one.trans_le hY
  let K := P.coverCost Y β (3 ^ P.entries.card) (3 + k * Y) * E' ^ Retained.coverDegree k m β
  have hK : 0 ≤ K := mul_nonneg (P.coverCost_nonneg hY₀.le β (by positivity) (by positivity))
    (pow_nonneg (zero_le_one.trans e.one_le) _)
  let D' := outputCoverCost m * (Y ^ (m * k) + K) * D * (if H ≤ side n then R ^ h else 1)
  have hD' : 0 ≤ D' := by unfold D'; split <;> positivity
  -- Choose a box containing the cell in the horizontal variable.
  have hbox (q : E k) (hq : q ∈ g.centers) :
      ∃ (c : E k) (r : ℝ), side n ≤ r ∧ (∀ x ∈ g.cell q, ‖x - c‖ ≤ r) ∧
        ∀ p, Q.tests (S ∩ shear c ⁻¹' LocalTrace.testBox r n p) ≤
          ENNReal.ofReal (D' * side n ^ (-(m : ℝ) - θ) * N *
            ((2 * (side n / r)) ^ (m * k) * (2 * side n) ^ m)) := by
    by_cases hmid : H ≤ side n
    · refine ⟨q, R, htR, ?_, ?_⟩
      · intro x hx
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp (g.cell_subset_ball q hx)).le
      · intro p
        refine (hscale.testBox_mass_of_expansion e hY₀.le hSY (hε.trans hmid)
          (g.bounded q hq) hR hR₁ p).trans (ENNReal.ofReal_le_ofReal ?_)
        unfold D'
        rw [ite_eq_left hmid]
        have hle : K ≤ Y ^ (m * k) + K := le_add_of_nonneg_left (by positivity)
        gcongr
    · refine ⟨0, Y, htR.trans g.radius_le, ?_, ?_⟩
      · intro x hx
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hx.1
      · intro p
        rw [shear_zero, preimage_id]
        refine (measure_mono inter_subset_right).trans
          ((hscale.testBox_mass_large hY p).trans (ENNReal.ofReal_le_ofReal ?_))
        unfold D'
        rw [ite_eq_right hmid, mul_one]
        have hle : Y ^ (m * k) ≤ Y ^ (m * k) + K := le_add_of_nonneg_right hK
        gcongr
  let W (q : E k) := ThinSets.localizedWeight g w q γ
  let f (q : E k) (p : Tests k m) := Q.traceBand (W q).val L u n p.1 p.2
  have hf (q) : Measurable (f q) := Q.measurable_traceBand (W q).property.1 L u n
  let a := C * D' * A * side n ^ (2 * ((z - θ) / 2 - m - L.length))
  have hcell (q : E k) (hq : q ∈ g.centers) :
      (∫⁻ p in S, ENNReal.ofReal (f q p ^ 2) ∂Q.tests) ≤
        ENNReal.ofReal a * Q.avg (Prod.fst ⁻¹' g.cell q) := by
    obtain ⟨c, r, htr, hsub, hmass⟩ := hbox q hq
    have hr := ht.trans_le htr
    have hs := htest Q n u A N D' hu hA hN hNM hD' hQ hheat S (Prod.fst ⁻¹' g.cell q)
      (W q).val c r hS hmat (measurable_fst (g.measurableSet_cell q))
      (fun _ hy ↦ ThinSets.weight_eq_zero g w q γ hy) hr ((div_le_one₀ hr).mpr htr)
      (W q).property.1 (W q).property.2
      (fun y hy ↦ hsub y.1 (ThinSets.support_weight g w q γ hy)) hmass
    refine le_trans ?_ hs
    refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
    simpa only [f, sq_abs, boxSup] using Q.traceBand_sq_le_localTraceBand_sup_sq
      (TraceInduction.weight_integrable Q (W q)) c hr L u n p
  refine (grid_sum_sq Q S g f hf (ENNReal.ofReal a) hcell).trans ?_
  refine (mul_le_mul_right hQ _).trans ?_
  have ha : 0 ≤ a := by unfold a; positivity
  rw [← ENNReal.ofReal_mul ha]
  unfold a D' K
  exact le_of_eq (congrArg ENNReal.ofReal (by ac_rfl))

end NullSections
