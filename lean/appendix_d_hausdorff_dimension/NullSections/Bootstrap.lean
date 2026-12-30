-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tails

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s q θ B M : ℝ} {R : ClassOf k m}

/-- When the comparison side is at least r^D, a gap of δ in the exponent
costs at most Dδ in the r loss. -/
theorem compare_depth {r T D ε η x y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hT : r ^ D ≤ T) (hxy : x ≤ y) (hgap : D * (y-x) ≤ ε-η) :
    r ^ (-η) * T ^ x ≤ r ^ (-ε) * T ^ y := by
  have hTpos : 0 < T := (Real.rpow_pos_of_pos hr _).trans_le hT
  calc
    _ ≤ r ^ (-ε + D * (y-x)) * T ^ x :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr1
        (by linarith)) (by positivity)
    _ = r ^ (-ε) * (r ^ D) ^ (y-x) * T ^ x := by
      rw [Real.rpow_add hr, Real.rpow_mul hr.le]
    _ ≤ r ^ (-ε) * T ^ (y-x) * T ^ x := by
      gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hTpos, sub_add_cancel]

theorem ProductTail.limit {y : ℝ} (h : ∀ x, x < y → ProductTail R x) :
    ProductTail R y := by
  intro D ε hD hε
  have hD0 : 0 < D := by linarith
  let δ := (ε/2)/D
  have hd : 0 < δ := by unfold δ; positivity
  apply (h (y-δ) (by linarith) D (ε/2) hD (half_pos hε)).of_eventually
  refine Eventually.of_forall fun n P _ ↦ Eventually.of_forall fun p hp ↦ ?_
  obtain ⟨l,hl,hb⟩ := hp
  refine ⟨l,hl, lt_of_le_of_lt (compare_depth (side_pos n) (side_le_one n) hl
    (by linarith : y-δ ≤ y) ?_) hb⟩
  have he : D*δ = ε/2 := by unfold δ; field_simp
  linarith

/-- These two intermediate bounds are the unsigned comparison and the
return from the finer scale. Neither is an external result. -/
def UnsignedStep (R : ClassOf k m) (s θ : ℝ) : Prop :=
  ∀ z : ℝ, s ≤ z → z < s+m → ProductTail R z →
    RatioTail R (min m ((z-θ)/2))

def FineStep (R : ClassOf k m) (s θ : ℝ) : Prop :=
  ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → ProductTail R z →
    RatioTail R ((z-θ)/2)

/-- The full product exponent follows after finitely many unsigned steps
and a limiting sequence of improvements with the single direction loss. -/
theorem product_tail_limit (H : Common R j s B M) (ht : θ < q)
    (hs : m + q < s) (hu : UnsignedStep R s θ) (hf : FineStep R s θ) :
    ProductTail R (2*s-θ) := by
  apply ProductTail.limit
  apply product_iteration (q := q) (by positivity) ht hs H.initial
    (fun _ _ le hy ↦ hy.mono le)
  · exact fun x hx hx' ha ↦ H.from_ratio (hu x hx hx' ha)
  intro x hx hx' ha z _ hz
  exact (H.from_ratio (hf x hx hx' ha)).mono (by linarith)

/-- The terminal ratio estimate retains the original denominator. -/
theorem ratio_tail_limit (H : Common R j s B M) (ht : θ < q)
    (hs : m + q < s) (hu : UnsignedStep R s θ) (hf : FineStep R s θ) :
    RatioTail R (s-θ) := by
  intro D ε hD hε
  have hD0 : 0 < D := by linarith
  let δ := (ε/2)/D
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,hx'⟩ := exists_between
    (max_lt (show s + (m:ℝ) < 2*s-θ by linarith)
      (show 2*s-θ-δ < 2*s-θ by linarith))
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  have ha := (product_tail_limit H ht hs hu hf).mono hx'.le
  apply (hf x hx₁.le hx' ha D (ε/2) hD (half_pos hε)).of_eventually
  refine Eventually.of_forall fun n P _ ↦ Eventually.of_forall fun p hp ↦ ?_
  obtain ⟨l,hl,hb⟩ := hp
  refine ⟨l,hl,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (compare_depth
    (side_pos n) (side_le_one n) hl (by linarith : (x-θ)/2 ≤ s-θ) ?_)
    (show 0 ≤ P.f l p from ENNReal.toReal_nonneg)) hb⟩
  have he : D*δ = ε/2 := by unfold δ; field_simp
  nlinarith

end NullSections
