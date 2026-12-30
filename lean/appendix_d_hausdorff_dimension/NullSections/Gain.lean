-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.PairingGap
public import NullSections.Restoration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {R : ClassOf k m} {s B M z a : ℝ}

/-- Selection of one sufficiently large common record in a putative failure set. -/
def RecordSelection (R : ClassOf k m) (z a : ℝ) : Prop :=
  ∀ (D L : ℕ), 1 ≤ D → D ≤ L → ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ P, R n P →
      ENNReal.ofReal (side n ^ c) * P.mass < P.joint (P.bad n D ε a) →
      ∃ S : Set (Sample k m), MeasurableSet S ∧
        ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S ∧
        Cross P S (L*n) (side n ^ (-η)) z ∧
        ∃ l ≤ D*n, ∀ p ∈ S, side n ^ (-ε) * side l ^ a * P.f l p < P.product l p

def ChargeLower (k m : ℕ) : Prop :=
  ∀ (P : Chart k m) {S : Set (Sample k m)} (hS : MeasurableSet S)
    (l : ℕ) {a b : ℝ}, 0 < a → 0 < b →
    (∀ p ∈ S, b * P.f l p < P.product l p) →
    ENNReal.ofReal (4*a) * P.mass ≤ P.joint S →
    ENNReal.ofReal (a^2*b/2) * P.joint S ≤ ∫⁻ p, charge P (P.cut S hS) l p ∂(P.cut S hS).joint

/-- Compare on the record itself, before excluding the samples with small numerators.
This cancels the actual mass even when it is polynomially small. -/
theorem ratio_from_pairing (H : Common R j s B M) (hB : 0 < B)
    (hupper : PairingBound R z a) (hsel : RecordSelection R z a)
    (hlower : ChargeLower k m) : RatioTail R a := by
  intro d ε hd hε
  obtain ⟨D,hD⟩ := exists_nat_gt d
  have hD1 : 1 ≤ D := by exact_mod_cast (hd.trans hD.le)
  obtain ⟨ψ,C,hψ,hev,hC,hcmp⟩ := Chart.charge_bound (k := k) (m := m) hB
  obtain ⟨L,hL,η,hη,hu⟩ := hupper ψ hψ hev D hD1 (ε/4) (by positivity)
  let δ := min η (ε/16)
  have hδ : 0 < δ := lt_min hη (by positivity)
  obtain ⟨c,hc,hs⟩ := hsel D L hD1 hL ε δ hε hδ
  have hsmall : δ < ε/8 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨c,hc,?_⟩
  filter_upwards [hu,hs,absorb_constant (C := 4) hsmall, pairing_gap (a := a) hC hε m]
    with n hun hsn hsn' hgap P hP
  refine (measure_mono (P.bad_depth_mono hD.le n ε a)).trans ?_
  by_contra! hfail
  obtain ⟨S,hS,hsize,hcross,l,hl,hbad⟩ := hsn P hP hfail
  have hsmaller : δ ≤ η := min_le_left _ _
  have hr := side_pos n
  have ht := side_pos l
  have hcut : ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S :=
    le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) hsmaller)) zero_le) hsize
  have hupper' := hun P hP S hS hcut
    (cross_mono hcross (Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n)
      (neg_le_neg hsmaller))) l hl
  have hmass : 0 < P.mass := lt_of_lt_of_le (bot_le.trans_lt hfail)
    (measure_mono (subset_univ _))
  have hw : 0 < P.joint S := lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr δ)).ne' hmass.ne') hsize
  have hrest : ENNReal.ofReal (4*side n ^ (ε/8)) * P.mass ≤ P.joint S :=
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsn') zero_le).trans hsize
  have hlo := hlower P hS l (Real.rpow_pos_of_pos hr (ε/8)) (by positivity) hbad hrest
  have hhi := hcmp P (H.valid n P hP).chart S hS l
  exact (hgap l (P.joint S) hw (measure_ne_top _ _)).not_ge
    (hlo.trans (hhi.trans (mul_le_mul_of_nonneg_left hupper' zero_le)))

end NullSections
