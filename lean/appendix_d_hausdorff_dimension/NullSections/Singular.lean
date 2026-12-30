-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Reductions

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

variable {k m j q : ℕ} {θ s B M : ℝ}

/-- A positive piece of the sliced flags. The second component is V, with
E = Vᗮ contained in W. Its marginal is comparable to the selected direction law.
All incidence and ball bounds refer to the operator-norm metric. -/
def Sliced (P : Chart k m) (q : ℕ) (θ : ℝ) (hq : q ≤ k) : Prop :=
  let Wlaw := grassmannian (m+k) (m+q) (Nat.add_le_add_left hq m)
  let directions := P.ξ.map graphSubspace
  ∃ (κ : Kernel (Gr (m+k) (m+q)) (Gr (m+k) k)) (D : ℝ) (c : ℝ≥0),
    0 < D ∧ 0 < c ∧
    (∀ᵐ W ∂Wlaw, κ W univ ≤ ENNReal.ofReal D ∧
      AllScaleBallBound (κ W) ((m:ℝ)*q-θ) D ∧
      ∀ᵐ (V : Gr (m+k) k) ∂κ W, V.1.orthogonal ≤ W.1) ∧
    Wlaw.bind κ ≤ directions ∧ directions ≤ (c : ℝ≥0∞) • Wlaw.bind κ

/-- A single nonzero chart suffices. This form permits discarding directions
where the marginal on the fixed flag piece is too small. -/
def SliceSelection (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M → 0 < P.mass →
    DirectionGrowth P θ →
    ∃ Q : Chart k m, Q.K = P.K ∧ Q.Valid j s B M ∧ 0 < Q.mass ∧
      DirectionGrowth Q θ ∧ Sliced Q q θ hq

def singleChart (P : Chart k m) : ClassOf k m := fun _ Q ↦ Q = P

theorem single_common {P : Chart k m} (hs : 0 ≤ s) (hM : 0 < M)
    (hv : P.Valid j s B M) : ∃ M' : ℝ, Common (singleChart P) j s B M' := by
  let M' := max M (P.ξ univ).toReal
  have hm : M ≤ M' := le_max_left _ _
  refine ⟨M', hM.trans_le hm, hs, ?_, ?_⟩
  · rintro _ Q (rfl : Q = P)
    refine ⟨hv.compact, hv.chart, hv.onK, ?_, ?_, hv.zero⟩
    · filter_upwards [hv.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hm)
    filter_upwards [hv.growth] with A hA t ht ht' x
    exact (hA t ht ht' x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hm (by positivity)))
  · intro n Q heq
    change Q = P at heq
    rw [heq]
    exact (ENNReal.ofReal_toReal (measure_ne_top P.ξ univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Analytic steps on a single selected flag piece. -/
def SingularSteps (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
    DirectionGrowth P θ → Sliced P q θ hq →
    UnsignedStep (singleChart P) s θ ∧ FineStep (singleChart P) s θ

def SingularInputs (k m j : ℕ) : Prop :=
  ∀ (s θ : ℝ) (q : ℕ) (hq : q < k),
    (m:ℝ)+j < s → s < (m:ℝ)+k → 0 < θ → θ < s-m-1 → j ≤ q → θ < q →
    (m:ℝ)+q < s → s ≤ (m:ℝ)+q+1 →
    SliceSelection k m j q s θ hq.le ∧ SingularSteps k m j q s θ hq.le

/-- Theorem 1.2 from singular chart selection, flag disintegration and the
two analytic improvements, with θ spent just once. -/
theorem direction_from_steps (K : Set (E (m+k)))
    (hsel : SingularSelection m k K j) (hsteps : SingularInputs k m j) :
    DirectionEstimate (m := m) (k := k) K j := by
  intro b hb _
  by_contra! hbad
  obtain ⟨θ,s,hθ,hθb,hθ',hbs,hsH,hfail⟩ := exceptional_threshold hb hbad
  have hs := hb.trans_lt hbs
  have hsn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have ht : θ < s-m-1 := by linarith
  obtain ⟨q,hjq,hqk,htq,hqs,hqs'⟩ := intermediate_rank hs hsn ht
  obtain ⟨P,B,M,hp,hg⟩ := hsel s θ hs hsH hθ ht hfail
  obtain ⟨hpiece,hest⟩ := hsteps s θ q hqk hs hsn hθ ht hjq htq hqs hqs'
  obtain ⟨Q,hK,hv,hmass,hgr,hflag⟩ :=
    hpiece P B M hp.bpos hp.mpos hp.valid hp.nonzero hg
  obtain ⟨hu,hf⟩ := hest Q B M hp.bpos hp.mpos hv hgr hflag
  obtain ⟨M',hcom⟩ := single_common (le_trans (by positivity) hs.le) hp.mpos hv
  have htprod := product_tail_limit hcom htq hqs hu hf
  have hprod : Q.Exponent (2*s-θ) := htprod.exponent (Eventually.of_forall fun _ ↦ rfl)
  have hQ : Selected K j s B M Q :=
    ⟨hp.bpos, hp.mpos, hv, hmass, hK.symm ▸ hp.dim⟩
  linarith [hQ.forces K hprod]

end NullSections
