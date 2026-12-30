-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MinorAlgebra
public import NullSections.InverseCover
public import NullSections.BandTaylor
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.ExpansionMinor

open MinorCount

/-! ### From a minor in one row to the inverse estimate

Use `exists_expansion` at a single scale. To fix the projection before
choosing the data, obtain `⟨L, σ, d⟩` from `exists_deletion`, then use
`d.expansion` or `d.expansion_of_bands` at each scale.
-/

variable {k m h : ℕ}

/-- Delete exactly the output at `j` and the indicated entries of row `j`.
The order of the deleted coordinates agrees with `MinorAlgebra.column s`. -/
structure Deletes (j : Fin m) (s : Fin h → Fin k) (L : Retained k m h)
    (σ : Fin (h + 1) ≃ L.Selected) : Prop where
  rows : L.rows = Finset.univ.erase j
  entries : L.entries = Finset.univ \ Finset.univ.image (fun i ↦ (j, s i))
  zero : L.splitCoord (.inr (σ 0)) = .inr j
  succ : ∀ i : Fin h, L.splitCoord (.inr (σ i.succ)) = .inl (j, s i)

/-- Use `s` itself to enumerate its image, even when it is not increasing. -/
theorem exists_deletion (j : Fin m) (s : Fin h → Fin k) (hs : Function.Injective s) :
    ∃ (L : Retained k m h) (σ : Fin (h + 1) ≃ L.Selected), Deletes j s L σ := by
  obtain ⟨cols, he, hc⟩ : ∃ cols : Finset (Fin k), cols = Finset.univ.image s ∧ cols.card = h :=
    ⟨_, rfl, by rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]⟩
  subst h
  let e : Fin cols.card ≃ ↥cols := Equiv.ofBijective
    (fun i ↦ ⟨s i, by rw [he]; exact Finset.mem_image_of_mem s (Finset.mem_univ i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hi ↦ hs (congrArg Subtype.val hi), by simp⟩)
  refine ⟨Retained.delete j cols, Retained.deleteOrder j cols e, rfl, ?_, rfl, fun i ↦ rfl⟩
  change Finset.univ \ cols.image (fun c ↦ (j, c)) = _
  conv_lhs => rw [he, Finset.image_image]
  rfl

variable {j : Fin m} {s : Fin h → Fin k} {L : Retained k m h}
    {σ : Fin (h + 1) ≃ L.Selected}

/-- Equality of matrices, with no permutation of the columns. -/
theorem Deletes.minor_eq (d : Deletes j s L σ)
    {G : Matrix (Fin (h + 1)) (Coord k m) ℝ} {V : MinorAlgebra.Rows k h}
    (hout : ∀ r, G r (.inr j) = V r none)
    (hrow : ∀ r c, G r (.inl (j, c)) = V r (some c)) :
    L.minor σ G = MinorAlgebra.minor V s := by
  ext r i
  change G r (L.splitCoord (.inr (σ i))) = V r (MinorAlgebra.column s i)
  cases i using Fin.cases with
  | zero => rw [d.zero]; exact hout r
  | succ i => rw [d.succ]; exact hrow r (s i)

/-- A common bound for the coefficients, Taylor error and inverse entries.
`D` is the reciprocal of the lower bound for the absolute determinant. -/
def cost (h : ℕ) (C D : ℝ) : ℝ :=
  1 + C + (h.factorial : ℝ) * C ^ h * D

theorem slow_cost (h : ℕ) {J : ℕ → ℕ} {C D : ℕ → ℝ} (hJ : Tendsto J atTop atTop)
    (hC : Slow J C) (hD : Slow J D) : Slow J (fun i ↦ cost h (C i) (D i)) :=
  Slow.add hJ (Slow.add hJ Slow.one hC)
    (((Slow.const hJ (h.factorial : ℝ)).mul (hC.pow h)).mul hD)

variable {S : Set (Point k m)} {C ε α L₀ : ℝ}
    {f : Point k m → Fin (h + 1) → ℝ}
    {G : Point k m → Matrix (Fin (h + 1)) (Coord k m) ℝ}
    {V : Point k m → MinorAlgebra.Rows k h}

/-- A uniform lower bound for the absolute determinant gives an expansion
on the same sample set, with the original functions and linearizations. -/
def Deletes.expansion (d : Deletes j s L σ)
    (hC : 0 ≤ C) (hα : 0 < α) (hL : 0 < L₀)
    (hsmall : ∀ x ∈ S, ∀ r, |f x r| ≤ ε)
    (hcoeff : ∀ x ∈ S, ∀ r i, |G x r i| ≤ C)
    (htaylor : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ r,
      |f y r - f x r - ((G x).mulVec (coord y - coord x)) r| ≤ C * dist x y ^ (1 + α))
    (hout : ∀ x ∈ S, ∀ r, G x r (.inr j) = V x r none)
    (hrow : ∀ x ∈ S, ∀ r c, G x r (.inl (j, c)) = V x r (some c))
    (hdet : ∀ x ∈ S, L₀ ≤ |(MinorAlgebra.minor (V x) s).det|) :
    L.Expansion σ S (cost h C L₀⁻¹) ε α := by
  have hbase : 1 + C ≤ cost h C L₀⁻¹ := le_add_of_nonneg_right (by positivity)
  have hle : C ≤ cost h C L₀⁻¹ := (le_add_of_nonneg_left zero_le_one).trans hbase
  refine {
    f := f
    G := G
    one_le := (le_add_of_nonneg_right hC).trans hbase
    pos := hα
    small := hsmall
    coeff := fun x hx r i ↦ (hcoeff x hx r i).trans hle
    nonsing := ?_
    inv_le := ?_
    taylor := fun x hx y hy hd r ↦ (htaylor x hx y hy hd r).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)) }
  · intro x hx
    rw [d.minor_eq (hout x hx) (hrow x hx)]
    exact abs_pos.mp (hL.trans_le (hdet x hx))
  · intro x hx a b
    rw [d.minor_eq (hout x hx) (hrow x hx)]
    have hV : ∀ r i, |V x r i| ≤ C := by
      intro r i
      cases i with
      | none => rw [← hout x hx]; exact hcoeff x hx r _
      | some c => rw [← hrow x hx]; exact hcoeff x hx r _
    refine (MinorAlgebra.abs_minor_inv_entry_le (V x) s hL (hdet x hx) hV a b).trans ?_
    rw [div_eq_mul_inv]
    exact le_add_of_nonneg_left (by positivity)

/-- Choose the projection and construct the expansion in one step. -/
theorem exists_expansion (j : Fin m) (s : Fin h → Fin k) (hs : Function.Injective s)
    (hC : 0 ≤ C) (hα : 0 < α) (hL : 0 < L₀)
    (hsmall : ∀ x ∈ S, ∀ r, |f x r| ≤ ε)
    (hcoeff : ∀ x ∈ S, ∀ r i, |G x r i| ≤ C)
    (htaylor : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ r,
      |f y r - f x r - ((G x).mulVec (coord y - coord x)) r| ≤ C * dist x y ^ (1 + α))
    (hout : ∀ x ∈ S, ∀ r, G x r (.inr j) = V x r none)
    (hrow : ∀ x ∈ S, ∀ r c, G x r (.inl (j, c)) = V x r (some c))
    (hdet : ∀ x ∈ S, L₀ ≤ |(MinorAlgebra.minor (V x) s).det|) :
    ∃ (L : Retained k m h) (σ : Fin (h + 1) ≃ L.Selected), Deletes j s L σ ∧
      ∃ E : L.Expansion σ S (cost h C L₀⁻¹) ε α, E.f = f ∧ E.G = G := by
  obtain ⟨L, σ, d⟩ := exists_deletion j s hs
  exact ⟨L, σ, d, d.expansion hC hα hL hsmall hcoeff htaylor hout hrow hdet, rfl, rfl⟩

/-- Specialization to a determinant of absolute value at least `1 / C`.
Only the one loss parameter `C` is needed. -/
def Deletes.expansion_one_div (d : Deletes j s L σ) (hC : 0 < C) (hα : 0 < α)
    (hsmall : ∀ x ∈ S, ∀ r, |f x r| ≤ ε)
    (hcoeff : ∀ x ∈ S, ∀ r i, |G x r i| ≤ C)
    (htaylor : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ r,
      |f y r - f x r - ((G x).mulVec (coord y - coord x)) r| ≤ C * dist x y ^ (1 + α))
    (hout : ∀ x ∈ S, ∀ r, G x r (.inr j) = V x r none)
    (hrow : ∀ x ∈ S, ∀ r c, G x r (.inl (j, c)) = V x r (some c))
    (hdet : ∀ x ∈ S, 1 / C ≤ |(MinorAlgebra.minor (V x) s).det|) :
    L.Expansion σ S (cost h C C) ε α := by
  simpa only [one_div, inv_inv] using
    d.expansion hC.le hα (one_div_pos.mpr hC) hsmall hcoeff htaylor hout hrow hdet

/-- Apply the band estimates on `S` directly to construct the expansion.
The minor uses the coefficients of the summed gradients. -/
def Deletes.expansion_of_bands (d : Deletes j s L σ)
    {K : ℝ} {u : Fin (h + 1) → ℕ → Point k m → ℝ}
    {g : Fin (h + 1) → ℕ → Point k m → (Point k m →L[ℝ] ℝ)}
    {D : Point k m → Fin (h + 1) → (Point k m →L[ℝ] ℝ)}
    (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L₀)
    (hsmall : ∀ x ∈ S, ∀ r, |f x r| ≤ ε)
    (hs : ∀ x ∈ S, ∀ r,
      BandTaylor.Center (u r) (g r) (fun z ↦ f z r) (fun z ↦ D z r) K α x)
    (hc : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 → ∀ r n, dist x y ≤ side n →
      |u r n y - u r n x - g r n x (y - x)| ≤ K * dist x y ^ 2 * side n ^ (α - 1))
    (hout : ∀ x ∈ S, ∀ r, BandTaylor.rows (D x) r (.inr j) = V x r none)
    (hrow : ∀ x ∈ S, ∀ r c, BandTaylor.rows (D x) r (.inl (j, c)) = V x r (some c))
    (hdet : ∀ x ∈ S, L₀ ≤ |(MinorAlgebra.minor (V x) s).det|) :
    L.Expansion σ S (cost h (BandTaylor.constant α * K) L₀⁻¹) ε α := by
  have hb := BandTaylor.row_bounds (F := f) (G := D) hα hα₁ le_rfl hs hc
  exact d.expansion (G := fun x ↦ BandTaylor.rows (D x))
    (mul_nonneg (BandTaylor.constant_pos hα hα₁).le hK) hα hL
    hsmall hb.1 hb.2 hout hrow hdet

/-- One projection and one order work at every scale. The expansion cost is
subpower whenever the initial cost and reciprocal determinant bound are. -/
theorem exists_expansion_sequence (j : Fin m) (s : Fin h → Fin k) (hs : Function.Injective s)
    {J : ℕ → ℕ} {C b ε : ℕ → ℝ} {S : ℕ → Set (Point k m)}
    {f : ℕ → Point k m → Fin (h + 1) → ℝ}
    {G : ℕ → Point k m → Matrix (Fin (h + 1)) (Coord k m) ℝ}
    {V : ℕ → Point k m → MinorAlgebra.Rows k h}
    (hJ : Tendsto J atTop atTop) (hslow : Slow J C) (hinv : Slow J (fun n ↦ (b n)⁻¹))
    (hC : ∀ n, 0 ≤ C n) (hα : 0 < α) (hb : ∀ n, 0 < b n)
    (hsmall : ∀ n, ∀ x ∈ S n, ∀ r, |f n x r| ≤ ε n)
    (hcoeff : ∀ n, ∀ x ∈ S n, ∀ r i, |G n x r i| ≤ C n)
    (htaylor : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, dist x y ≤ 1 → ∀ r,
      |f n y r - f n x r - ((G n x).mulVec (coord y - coord x)) r| ≤
        C n * dist x y ^ (1 + α))
    (hout : ∀ n, ∀ x ∈ S n, ∀ r, G n x r (.inr j) = V n x r none)
    (hrow : ∀ n, ∀ x ∈ S n, ∀ r c, G n x r (.inl (j, c)) = V n x r (some c))
    (hdet : ∀ n, ∀ x ∈ S n, b n ≤ |(MinorAlgebra.minor (V n x) s).det|) :
    Slow J (fun n ↦ cost h (C n) (b n)⁻¹) ∧
      ∃ (L : Retained k m h) (σ : Fin (h + 1) ≃ L.Selected), Deletes j s L σ ∧
        ∃ E : ∀ n, L.Expansion σ (S n) (cost h (C n) (b n)⁻¹) (ε n) α,
          ∀ n, (E n).f = f n ∧ (E n).G = G n := by
  obtain ⟨L, σ, d⟩ := exists_deletion j s hs
  exact ⟨slow_cost h hJ hslow hinv, L, σ, d,
    fun n ↦ d.expansion (hC n) hα (hb n) (hsmall n) (hcoeff n) (htaylor n)
      (hout n) (hrow n) (hdet n),
    fun _ ↦ ⟨rfl, rfl⟩⟩

end NullSections.ExpansionMinor
