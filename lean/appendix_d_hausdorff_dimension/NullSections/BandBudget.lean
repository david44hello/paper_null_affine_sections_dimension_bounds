-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BandSums
public import NullSections.DeepCost

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-- Estimate an integral by the costs of a convergent signed expansion.
Truncation at the quantity being estimated gives an integrable majorant. -/
theorem integral_le_costs {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {F : ℕ → X → ℝ} {b : ℕ → ℝ} (hf : Integrable f μ)
    (hF : ∀ i, Integrable (F i) μ) (hb : Summable b)
    (hbound : ∀ i, (∫ x, ‖F i x‖ ∂μ) ≤ b i)
    (hs : ∀ᵐ x ∂μ, ∃ y : ℝ, f x ≤ y ∧ HasSum (fun i ↦ F i x) y) :
    (∫ x, f x ∂μ) ≤ ∑' i, b i := by
  let S (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, ‖F i x‖
  let G (n : ℕ) (x : X) := min (f x) (S n x)
  have hint (n) : Integrable (S n) μ :=
    integrable_finsetSum _ fun i _ ↦ (hF i).norm
  have hmeas (n) : Integrable (G n) μ := hf.inf (hint n)
  have hdom (n) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ ‖f x‖ := by
    refine ae_of_all _ fun x ↦ ?_
    have hpos : 0 ≤ S n x := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans hpos),
      (min_le_left _ _).trans (le_abs_self _)⟩
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (f x)) := by
    filter_upwards [hs] with x hx
    obtain ⟨y,hxy,hy⟩ := hx
    have hlim := (tendsto_const_nhds (x := f x)).min hy.tendsto_sum_nat
    rw [min_eq_left hxy] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_
      (fun i ↦ min_le_left _ _)
    exact fun i ↦ min_le_min le_rfl (Finset.sum_le_sum fun n _ ↦ le_abs_self _)
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ (hmeas n).aestronglyMeasurable) hf.norm hdom ht
  apply le_of_tendsto_of_tendsto hlim hb.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun n ↦ ?_
  refine (integral_mono (hmeas n) (hint n) (fun x ↦ min_le_right _ _)).trans ?_
  unfold S
  rw [integral_finsetSum _ (fun i _ ↦ (hF i).norm)]
  exact Finset.sum_le_sum fun i _ ↦ hbound i

/-- Recombine the two frequency ranges with the discarded mass. -/
theorem sum_deep_bands {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m J G : ℕ} {κ α C : ℝ} {g e : X → ℝ} {F : ℕ → X → ℝ}
    (hκ : 0 < κ) (hg : Integrable g μ) (he : Integrable e μ) (hF : ∀ i, Integrable (F i) μ)
    (hsmall : ∀ i < G*J, (∫ x, ‖F i x‖ ∂μ) ≤
      C * (min 1 ((side J / side i)^2) * side i ^ α))
    (hbig : ∀ i, G*J ≤ i → (∫ x, ‖F i x‖ ∂μ) ≤
      C * (side J ^ (-(m:ℝ)-3) * side i ^ κ))
    (hloss : (∫ x, e x ∂μ) ≤ C / side J ^ (-(m:ℝ)-3))
    (hrep : ∀ᵐ x ∂μ, ∃ y, g x ≤ y + side J ^ (-(m:ℝ)) * e x ∧ HasSum (fun i ↦ F i x) y) :
    (∫ x, g x ∂μ) ≤ C * deepCost m α κ G J := by
  let f i := min 1 ((side J / side i)^2) * side i ^ α
  let M := side J ^ (-(m:ℝ)-3)
  let b i := if i < G*J then C * f i else C * (M * side i ^ κ)
  have htail : (fun i ↦ b (i + G*J)) = fun i ↦ C * (M * side (G*J+i) ^ κ) := by
    ext i
    simp [b, Nat.add_comm i (G*J)]
  have hb : Summable b := by
    rw [← summable_nat_add_iff (G*J), htail]
    exact ((deep_tail_hasSum hκ G J).summable.mul_left M).mul_left C
  have hbound (i) : (∫ x, ‖F i x‖ ∂μ) ≤ b i := by
    unfold b
    split
    · exact hsmall _ (by assumption)
    exact hbig _ (by omega)
  have hrep' : ∀ᵐ x ∂μ, ∃ y, g x - side J ^ (-(m:ℝ)) * e x ≤ y ∧ HasSum (fun i ↦ F i x) y := by
    filter_upwards [hrep] with x hx
    obtain ⟨y,hxy,h⟩ := hx
    exact ⟨y,sub_le_iff_le_add.mpr hxy,h⟩
  have h := integral_le_costs (hg.sub (he.const_mul (side J ^ (-(m:ℝ))))) hF hb hbound hrep'
  simp only [Pi.sub_apply] at h
  rw [integral_sub hg (he.const_mul _), integral_const_mul, sub_le_iff_le_add] at h
  have ht := side_pos J
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hloss (by positivity))).trans_eq ?_)
  have hrange : ∑ i ∈ Finset.range (G*J), b i = C * ∑ i ∈ Finset.range (G*J), f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
  rw [← hb.sum_add_tsum_nat_add (G*J), hrange, htail, tsum_mul_left, tsum_mul_left]
  unfold deepCost
  dsimp only [M, f]
  ring

end NullSections
