-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Endpoints
public import NullSections.Initial
public import NullSections.ReturnCost

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}

/-- Comparing at the desired scale from cancellation at the terminal depth.
The loss is measured against the starting side, and the factor w is preserved. -/
theorem pairing_of_endpoints (H : Common R j s B M) (hd : GaussianDifferences R θ)
    (hα : 0 < (z-θ)/2-m) (ht : Endpoints R z ((z-θ)/2-m)) :
    PairingBound R z ((z-θ)/2) := by
  intro ψ hψ _ D hD ε hε
  let α := (z-θ)/2-m
  obtain ⟨K,hK,hψ'⟩ := pairing_le_gaussian (k := k) hψ
  obtain ⟨V,hV,hiv⟩ := record_initial_and_top H hd
  obtain ⟨β,hβ,hβα,hne,hpow⟩ := return_cost D K V hK hV hα hε
  have hA : 0 < (D:ℝ)*α := mul_pos (by exact_mod_cast Nat.zero_lt_of_lt hD) hα
  obtain ⟨L,hL,η,hη,hend⟩ := ht D hD (D*α) hA
  obtain ⟨C,hC,hrec⟩ := dop_decay_with_error (M := k+m) hβ hne
  let δ := min η (ε/2)
  refine ⟨L,hL,δ,lt_min hη (half_pos hε),?_⟩
  filter_upwards [hend,hpow C hC] with n hn hcost P hp S hS hmass hcross l hl
  have hle : δ ≤ η := min_le_left _ _
  have hr := side_pos n
  have hw : ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S :=
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) hle)) zero_le).trans hmass
  obtain ⟨J,hJ,hJL,hj⟩ := hn P hp S hS hw (cross_mono hcross
    (Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) (neg_le_neg hle)))
  let Q := P.cut S hS
  obtain ⟨hstart,htop⟩ := hiv n P hp S hS (L*n) z δ ε β hε (min_le_right _ _) hβα.le hcross
  have hseq := hrec Q.gaussian (V * side n ^ (-(ε/4)) * (P.joint S).toReal)
    (side n ^ ((D:ℝ)*α) * (P.joint S).toReal) J (by positivity) (by positivity) hstart
    (fun i hi ↦ htop i (hi.trans hJL)) (fun j hj' hlt ↦ hj j hj' (hlt.trans hβα))
    l (hl.trans hJ)
  have he := hψ' Q l
  change pairing Q ψ l ≤ ENNReal.ofReal K * (∫⁻ A, ENNReal.ofReal (gaussSeq Q A l) ∂Q.ξ) at he
  rw [← Q.gaussian_eq, ← ENNReal.ofReal_mul hK.le] at he
  refine he.trans ?_
  have htl := side_pos l
  have hlr := hcost l hl (P.joint S).toReal ENNReal.toReal_nonneg
  rw [abs_of_nonneg (Q.gaussian_nonneg l)] at hseq
  have hfin := ENNReal.ofReal_toReal (measure_ne_top P.joint S)
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hseq hK.le).trans hlr)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), hfin]

/-- A single endpoint hypothesis now suffices for the whole matrix comparison. -/
def MatrixEndpoints (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    ∀ z : ℝ, s+m ≤ z → z < 2*s → Endpoints (largeProblems k m j s B M C) z (z/2-m)

theorem matrix_return_of_endpoints (hk : 1 ≤ k) (hm : 1 ≤ m) (hs : (m:ℝ) < s)
    (h : MatrixEndpoints k m j s) : MatrixReturn k m j s := by
  intro B M C hB hM hC z hlo hhi
  obtain ⟨_,hc⟩ := large_common k m j s B M C
    ((by positivity : 0 ≤ (m:ℝ)).trans hs.le) hM
  have hd := matrix_differences hk hm hB j s M C
  have ht := h B M C hB hM hC z hlo hhi
  have ha : 0 < (z-0)/2-m := by linarith
  simpa only [sub_zero] using pairing_of_endpoints hc hd ha (by simpa only [sub_zero] using ht)

end NullSections
