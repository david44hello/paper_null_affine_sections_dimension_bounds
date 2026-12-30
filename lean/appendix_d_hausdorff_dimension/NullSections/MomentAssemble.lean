-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.NormalMoments
public import NullSections.MomentGain

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Assembling the normal moment estimate on the retained samples

The two band sums have square-integrable majorants. The coarse term and the
recurrence error stay pointwise, so their use in the contradiction requires
no upper bound on the mass. The measure may already be restricted.
-/

namespace MomentAssemble

open NormalMoments MinorAlgebra Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type} {S : Finset ι} {k h D : ℕ}
  {B R H a i C P W : ℝ}

/-- Input for one ordered monomial. The bands, including their finite sets
of levels, may depend on the monomial. `P` bounds all coarse levels together
at a single center. Only the sums of squares need to be integrable. -/
def LocalBands (μ : Measure Ω) (S : Finset ι) (f : Ω → ι → ℝ)
    (R H h a i C P : ℝ) : Prop :=
  ∃ (s t : Finset ℕ) (G F : ℕ → Ω → ι → ℝ),
    (∀ n ∈ s, side n ≤ R) ∧
    (∀ n ∈ t, side n ≤ H) ∧
    (∀ᵐ x ∂μ, ∀ q ∈ S, |f x q| ≤
      (∑ n ∈ s, |G n x q|) + (∑ n ∈ t, |F n x q|) + P) ∧
    (∀ n ∈ s, Integrable (fun x ↦ ∑ q ∈ S, (G n x q) ^ 2) μ) ∧
    (∀ n ∈ s, (∫ x, ∑ q ∈ S, (G n x q) ^ 2 ∂μ) ≤
      C * R ^ h * side n ^ (2 * (a - i))) ∧
    (∀ n ∈ t, Integrable (fun x ↦ ∑ q ∈ S, (F n x q) ^ 2) μ) ∧
    (∀ n ∈ t, (∫ x, ∑ q ∈ S, (F n x q) ^ 2 ∂μ) ≤
      C * side n ^ (2 * (a - i)))

/-- The ordered words through degree `D`, including the empty word. -/
def wordCount (k D : ℕ) : ℝ := ∑ l ∈ Finset.range (D + 1), (k : ℝ) ^ l

theorem wordCount_nonneg (k D : ℕ) : 0 ≤ wordCount k D :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Intermediate estimate before the recurrence error is added. -/
private def Split (μ : Measure Ω) (f : Ω → ℝ) (M F U : ℝ) : Prop :=
  ∃ m r : Ω → ℝ, (∀ᵐ x ∂μ, f x ≤ m x + r x + U) ∧
    MomentBound μ m M ∧ MomentBound μ r F

private theorem Split.sum {J : Type*} {s : Finset J} {f : J → Ω → ℝ} {M F U : J → ℝ}
    (hs : ∀ j ∈ s, Split μ (f j) (M j) (F j) (U j)) :
    Split μ (fun x ↦ ∑ j ∈ s, f j x) (∑ j ∈ s, M j) (∑ j ∈ s, F j) (∑ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : MomentBound μ (fun _ ↦ 0) 0 :=
      ⟨0, MemLp.zero, ae_of_all _ fun _ ↦ by simp, by simp⟩
    exact ⟨_, _, ae_of_all _ fun _ ↦ by simp, hz, hz⟩
  | @insert j s hj ih =>
    obtain ⟨m, r, hsplit, hm, hr⟩ := hs j (Finset.mem_insert_self _ _)
    obtain ⟨m', r', hsplit', hm', hr'⟩ := ih fun a ha ↦ hs a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert hj]
    refine ⟨_, _, ?_, hm.add hm', hr.add hr'⟩
    filter_upwards [hsplit, hsplit'] with x hx hx'
    exact (add_le_add hx hx').trans_eq (by ring)

private theorem Split.words {f : (l : ℕ) → (Fin l → Fin k) → Ω → ℝ} {M F U : ℝ}
    (hs : ∀ l ≤ D, ∀ γ, Split μ (f l γ) M F U) :
    Split μ (fun x ↦ ∑ l ∈ Finset.range (D + 1), ∑ γ, f l γ x)
      (wordCount k D * M) (wordCount k D * F) (wordCount k D * U) := by
  unfold wordCount
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Split.sum (f := fun l x ↦ ∑ γ, f l γ x) fun l hl ↦ ?_
  simpa using Split.sum (s := Finset.univ) (f := f l)
    (M := fun _ ↦ M) (F := fun _ ↦ F) (U := fun _ ↦ U)
    (fun γ _ ↦ hs l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) γ)

private theorem LocalBands.split {f w : Ω → ι → ℝ} {d : ℝ}
    (hf : LocalBands μ S f R H d a i C P)
    (hR : 0 < R) (hH : 0 ≤ H) (ha : i < a) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hw : ∀ᵐ x ∂μ, ∀ q ∈ S, 0 ≤ w x q ∧ w x q ≤ 1)
    (hcount : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ W * R ^ (-d)) :
    Split μ (fun x ↦ ∑ q ∈ S, w x q * |f x q|)
      (max W C * momentGeom (a - i) * R ^ (a - i))
      (max W C * momentGeom (a - i) * R ^ (-d/2) * H ^ (a - i))
      (W * R ^ (-d) * P) := by
  obtain ⟨s, t, G, F, hs, ht, hlocal, hG, hshear, hF, hfine⟩ := hf
  have hC := hW.trans (le_max_left W C)
  have hcount' : ∀ᵐ x ∂μ, ∑ q ∈ S, w x q ≤ max W C * R ^ (-d) :=
    hcount.mono fun _ hc ↦ hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hm := moment_shear_bands hC hR ha hs hw hcount' hG fun n hn ↦
    (hshear n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg (side_pos n).le _))
  have hr := moment_fine_bands hC hR ha hH ht hw hcount' hF fun n hn ↦
    (hfine n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (side_pos n).le _))
  rw [mul_right_comm (max W C) (R ^ (-d/2))] at hr
  refine ⟨_, _, ?_, hm, hr⟩
  filter_upwards [hw, hcount, hlocal] with x hx hc hl
  refine (Finset.sum_le_sum (s := S) fun q hq ↦
    mul_le_mul_of_nonneg_left (hl q hq) (hx q hq).1).trans ?_
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := s), Finset.sum_comm (s := S) (t := t),
    ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hP)

/-! ### The four estimates for the contradiction -/

/-- In order, the shear and fine L² costs, the pointwise coarse cost, and the
pointwise error from the extensions. Take the last two functions constant
when applying `moment_gain_contradiction`. -/
def Bound (μ : Measure Ω) (f : Ω → ℝ) (M F U E : ℝ) : Prop :=
  ∃ m r : Ω → ℝ, (∀ᵐ x ∂μ, |f x| ≤ m x + r x + U + E) ∧
    MomentBound μ m M ∧ MomentBound μ r F

variable {f : Ω → ℝ} {M F U E₀ : ℝ}

theorem Bound.weaken {M' F' U' E' : ℝ} (hb : Bound μ f M F U E₀)
    (hm : M ≤ M') (hr : F ≤ F') (hu : U ≤ U') (he : E₀ ≤ E') :
    Bound μ f M' F' U' E' := by
  obtain ⟨m, r, hsplit, hM, hF⟩ := hb
  exact ⟨m, r, hsplit.mono fun _ hx ↦ hx.trans (add_le_add (add_le_add le_rfl hu) he),
    hM.weaken hm, hF.weaken hr⟩

/-- On a finite measure space the pointwise terms cost just the square root
of the mass. No measurability of `f` or of the angular weights is needed. -/
theorem Bound.momentBound [IsFiniteMeasure μ] (hb : Bound μ f M F U E₀) :
    MomentBound μ (fun x ↦ |f x|) (M + F + |U + E₀| * Real.sqrt (μ.real univ)) := by
  obtain ⟨m, r, hsplit, hM, hF⟩ := hb
  have hc : MomentBound μ (fun _ ↦ U + E₀) (|U + E₀| * Real.sqrt (μ.real univ)) := by
    refine ⟨fun _ ↦ |U + E₀|, memLp_const _, ae_of_all _ fun _ ↦ le_rfl, ?_⟩
    rw [lpNorm_const' (by norm_num) (by norm_num), Real.norm_eq_abs, abs_abs,
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  obtain ⟨g, hg, hle, hcost⟩ := (hM.add hF).add hc
  refine ⟨g, hg, ?_, hcost⟩
  filter_upwards [hsplit, hle] with x hx hy
  rw [abs_abs]
  rw [add_assoc (m x + r x)] at hx
  exact hx.trans ((le_abs_self _).trans hy)

/-! ### Assembly on a grid -/

/-- The coefficient of `R^(-h)` in the count of angular weights. -/
def planeCost (k h D : ℕ) (B : ℝ) : ℝ :=
  21 ^ k * B ^ h * momentGeom ((D : ℝ) - k)

theorem planeCost_nonneg (hB : 1 ≤ B) (hD : k < D) (h : ℕ) :
    0 ≤ planeCost k h D B := by
  have hg := momentGeom_pos (sub_pos.mpr (show (k : ℝ) < D by exact_mod_cast hD))
  have hb := zero_le_one.trans hB
  unfold planeCost
  positivity

/-- A common coefficient for the two L² costs. -/
def bandCost (k h D : ℕ) (B C a i : ℝ) : ℝ :=
  wordCount k D * (max (planeCost k h D B) C * momentGeom (a - i))

/-- The coefficient multiplying the extension threshold and `R^(-k-1)`. -/
def errorCost (k D : ℕ) (B L : ℝ) : ℝ :=
  (3 * B) ^ k * D * ((k : ℝ) ^ D / L)

variable {α : Type*} {A : Set (E k)} {g : PlaneGrid A B R}
  {T : Ω → (α → ℝ) →ₗ[ℝ] ℝ} {y : α → E k} {φ : α → ℝ}
  {u : Fin (h + 1) → α → ℝ} {s : Fin h → Fin k} {L ε : ℝ}

/-- The input required of the weights used in `SmallExtensions`. -/
def GridBands (μ : Measure Ω) (g : PlaneGrid A B R) (T : Ω → (α → ℝ) →ₗ[ℝ] ℝ)
    (y : α → E k) (φ : α → ℝ) (D h : ℕ) (H a i C P : ℝ) : Prop :=
  ∀ l ≤ D, ∀ γ : Fin l → Fin k, LocalBands μ g.centers
    (fun x q ↦ T x (weight g y φ q γ)) R H h a i C P

/-- Sum the local estimates against the plane determined by the selected
rows at each sample. No measurable choice of plane or normal is used.
The pointwise coarse bound `P` is per monomial and per center. -/
theorem assemble (hB : 1 ≤ B) (hR : R ≤ 1) (hD : k < D)
    (hH : 0 ≤ H) (ha : i < a) (hP : 0 ≤ P)
    (hL : 0 < L) (hε : 0 ≤ ε) (hsupp : Function.support φ ⊆ y ⁻¹' A)
    (hminor : ∀ᵐ x ∂μ, L ≤ |(minor (momentRows (T x) y u) s).det|)
    (hext : ∀ᵐ x ∂μ, SmallExtensions g (T x) y φ u s D ε)
    (hbands : GridBands μ g T y φ D h H a i C P) :
    Bound μ (fun x ↦ T x φ)
      (bandCost k h D B C a i * R ^ (a - i))
      (bandCost k h D B C a i * R ^ (-(h : ℝ)/2) * H ^ (a - i))
      (wordCount k D * planeCost k h D B * R ^ (-(h : ℝ)) * P)
      (errorCost k D B L * ε * R ^ (-(k : ℝ) - 1)) := by
  let w : Ω → E k → ℝ := fun x q ↦
    momentWeight D R (infDist q (positions (momentRows (T x) y u)))
  have hw : ∀ᵐ x ∂μ, ∀ q ∈ g.centers, 0 ≤ w x q ∧ w x q ≤ 1 :=
    ae_of_all _ fun _ _ _ ↦ momentWeight_mem D g.radius_pos _
  have hcount : ∀ᵐ x ∂μ, ∑ q ∈ g.centers, w x q ≤ planeCost k h D B * R ^ (-(h : ℝ)) := by
    filter_upwards [hminor] with x hx
    unfold planeCost
    rw [mul_right_comm _ (momentGeom _)]
    exact NormalMoments.weight_count g (T x) y u s hL hx hR hB hD
  obtain ⟨m, r, hsplit, hm, hr⟩ := Split.words
    (f := fun l (γ : Fin l → Fin k) x ↦
      ∑ q ∈ g.centers, w x q * |T x (weight g y φ q γ)|)
    (D := D) fun l hl γ ↦ (hbands l hl γ).split g.radius_pos hH ha
      (planeCost_nonneg hB hD h) hP hw hcount
  refine ⟨m, r, ?_, ?_, ?_⟩
  · filter_upwards [hminor, hext, hsplit] with x hx he hs
    have hsum : (∑ q ∈ g.centers, w x q * momentSum g (T x) y φ D q) =
        ∑ l ∈ Finset.range (D + 1), ∑ γ : Fin l → Fin k,
          ∑ q ∈ g.centers, w x q * |T x (weight g y φ q γ)| := by
      simp only [momentSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    refine (backward_bound g (T x) y φ u s hL hx hε he hsupp).trans ?_
    refine add_le_add ((hsum.le.trans hs).trans_eq ?_) (le_of_eq ?_)
    · simp only [mul_assoc]
    · unfold errorCost
      ring
  · simpa only [bandCost, mul_assoc] using hm
  · simpa only [bandCost, mul_assoc] using hr

/-- Insert the product-rank bound for `X = Q(R)` into the coarse estimate.
Here `K` already includes the geometric sum of the coarse levels and `J` is
the coefficient in the rank bound. The four powers are those used by
`MomentPowers.eventually_contradiction`, with `H` the fine cutoff. -/
theorem assemble_powers {m z θ K X J : ℝ}
    (hB : 1 ≤ B) (hR : R ≤ 1) (hD : k < D)
    (hH : 0 ≤ H) (ha : i < a) (ha' : a = (z - θ)/2 - m)
    (hK : 0 ≤ K) (hx : 0 ≤ X) (hX : X ≤ J * R ^ (z - m - θ + h + 1))
    (hL : 0 < L) (hε : 0 ≤ ε) (hsupp : Function.support φ ⊆ y ⁻¹' A)
    (hminor : ∀ᵐ x ∂μ, L ≤ |(minor (momentRows (T x) y u) s).det|)
    (hext : ∀ᵐ x ∂μ, SmallExtensions g (T x) y φ u s D ε)
    (hbands : GridBands μ g T y φ D h H a i C (K * X * R ^ (-m - i))) :
    Bound μ (fun x ↦ T x φ)
      (bandCost k h D B C a i * R ^ (a - i))
      (bandCost k h D B C a i * R ^ (-(h : ℝ)/2) * H ^ (a - i))
      (wordCount k D * planeCost k h D B * K * J * R ^ (2*a - i + 1))
      (errorCost k D B L * ε * R ^ (-(k : ℝ) - 1)) := by
  have hR0 := g.radius_pos
  have hP : 0 ≤ K * X * R ^ (-m - i) := by positivity
  refine (assemble hB hR hD hH ha hP hL hε hsupp hminor hext hbands).weaken
    le_rfl le_rfl ?_ le_rfl
  calc
    _ = wordCount k D * planeCost k h D B * K * (X * R ^ (-m - i - h)) := by
      rw [sub_eq_add_neg (-m - i), Real.rpow_add hR0]
      ring
    _ ≤ _ := by
      rw [mul_assoc _ J]
      exact mul_le_mul_of_nonneg_left (moment_coarse hR0 ha' hX)
        (mul_nonneg (mul_nonneg (wordCount_nonneg _ _) (planeCost_nonneg hB hD _)) hK)

/-- At a fixed depth, convert the four costs into the last five hypotheses
of `MomentPowers.eventually_contradiction`. For `assemble_powers`, use
`H = side n ^ c` and `Z = errorCost k D B L * ε`. -/
theorem Bound.for_powers {n : ℕ} {c δ κ d p K J Z : ℝ}
    (hb : Bound μ f (K * R ^ (a - i)) (K * R ^ (-d/2) * (side n ^ c) ^ (a - i))
      (J * R ^ (2*a - i + 1)) (Z * R ^ (-p - 1)))
    (hR : 0 ≤ R) (hK : K ≤ side n ^ (-δ)) (hJ : J ≤ side n ^ (-δ))
    (hZ : Z ≤ side n ^ (-δ) * side n ^ κ) :
    ∃ M F U E : Ω → ℝ,
      (∀ᵐ x ∂μ, |f x| ≤ M x + F x + U x + E x) ∧
      MomentBound μ M (side n ^ (-δ) * R ^ (a - i)) ∧
      MomentBound μ F (side n ^ (-δ) * R ^ (-d/2) * (side n ^ c) ^ (a - i)) ∧
      (∀ᵐ x ∂μ, U x ≤ side n ^ (-δ) * R ^ (2*a - i + 1)) ∧
      (∀ᵐ x ∂μ, E x ≤ side n ^ (-δ) * side n ^ κ * R ^ (-p - 1)) := by
  obtain ⟨M, F, hs, hm, hf⟩ := hb
  refine ⟨M, F, fun _ ↦ J * R ^ (2*a - i + 1), fun _ ↦ Z * R ^ (-p - 1), hs,
    hm.weaken ?_, hf.weaken ?_, ae_of_all _ fun _ ↦ ?_, ae_of_all _ fun _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right hK (by positivity)
  · have ht := side_pos n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
      (by positivity)
  · exact mul_le_mul_of_nonneg_right hJ (by positivity)
  · exact mul_le_mul_of_nonneg_right hZ (by positivity)

end MomentAssemble

end NullSections
