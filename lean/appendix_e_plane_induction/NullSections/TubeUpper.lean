-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Tube
public import NullSections.Disintegration
public import NullSections.Profiles
public import NullSections.Spatial
public import NullSections.Projection
public import NullSections.Rates
public import NullSections.Dimension

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ} {D g h p H : ℝ} {P : Chart k m}

private lemma tubeUpper_zpow_neg_eq_side (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = side n := by
  unfold side
  first
  | rfl
  | simp [zpow_neg, zpow_natCast, inv_pow, one_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma tubeUpper_mem_spatialCube_self {k m : ℕ} (n : ℕ) (x : Z k m) :
    x ∈ spatialCube n (spatialCell n x) := by
  first
  | rfl
  | exact ⟨rfl, rfl⟩
  | exact ⟨fun _ => rfl, fun _ => rfl⟩
  | simp [spatialCube, spatialCell, horizCube, outputCube]

/-- An upper exponent H for the projected individual cell masses gives the tube estimate (2.1). -/
theorem tube_of_upper (hbk : b < k) (h : ∀ᵐ ω ∂draws P, Upper (fRate P ω b) H) :
    Tube P hbk.le H := by
  refine ⟨Real.sqrt (max b m) + 1, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one,
    fun η hη => ?_⟩
  filter_upwards [h, Fcell_pos_ae_all P] with ω hω hpos
  filter_upwards [hω η hη, eventually_gt_atTop 0] with n hn hnpos
  have hrate : rate n (Fcell P ω b n) ≤ H + η := by
    dsimp only [fRate] at hn
    linarith
  have hle : side n ^ (H + η) ≤ Fcell P ω b n :=
    (rate_le_iff hnpos (hpos b n)).mp hrate
  calc ENNReal.ofReal (side n ^ (H + η))
      ≤ ENNReal.ofReal (Fcell P ω b n) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (P.σ ω.1.1 (cellPre hbk.le ω n)).toReal := by
        rw [Fcell, dif_pos hbk]
    _ ≤ P.σ ω.1.1 (cellPre hbk.le ω n) := ENNReal.ofReal_toReal_le
    _ ≤ P.σ ω.1.1 {x | dist (proj hbk.le ω.1.1 ω.2 x) (proj hbk.le ω.1.1 ω.2 ω.1.2) ≤
          (Real.sqrt (max b m) + 1) * side n} := by
        refine measure_mono fun x hx => ?_
        have hx' : proj hbk.le ω.1.1 ω.2 x ∈
            spatialCube n (spatialCell n (proj hbk.le ω.1.1 ω.2 ω.1.2)) := hx
        calc dist (proj hbk.le ω.1.1 ω.2 x) (proj hbk.le ω.1.1 ω.2 ω.1.2)
            ≤ Real.sqrt (max b m) * (2 : ℝ) ^ (-(n : ℤ)) :=
              spatialCube_dist_le hx' (tubeUpper_mem_spatialCube_self n _)
          _ = Real.sqrt (max b m) * side n := by rw [tubeUpper_zpow_neg_eq_side]
          _ ≤ (Real.sqrt (max b m) + 1) * side n :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (by rw [← tubeUpper_zpow_neg_eq_side]; exact zpow_nonneg (by norm_num) _)

/-- Suppose that on every conditional quotient chart lower exponents x of the average and y of the
individual masses imply an upper exponent z of the individual masses. Then the same implication
holds for the original family. -/
theorem upper_of_slices (setup : Setup P j D) (hb : 2 ≤ b) (hbk : b < k) (x y z : ℝ)
    (hc : ∀ R : Chart b m, SliceLaw R j (loss k D) → ∀ᵐ a ∂R.joint,
      Lower (massRate (chartMasses R a).1) x → Lower (massRate (chartMasses R a).2.1) y →
      Upper (massRate (chartMasses R a).2.1) z)
    (hq : ∀ᵐ ω ∂draws P, Lower (qRate P ω b) x) (hf : ∀ᵐ ω ∂draws P, Lower (fRate P ω b) y) :
    ∀ᵐ ω ∂draws P, Upper (fRate P ω b) z := by
  let S : Set Profile := {u | Lower (massRate u.1) x → Lower (massRate u.2.1) y →
    Upper (massRate u.2.1) z}
  have h1 : MeasurableSet {u : Profile | Lower (massRate u.1) x} :=
    measurable_above (fun u : Profile => massRate u.1) (fun _ _ => x)
      (measurable_rate (q := fun u : Profile => u.1) measurable_fst)
      (fun _ => measurable_const)
  have h2 : MeasurableSet {u : Profile | Lower (massRate u.2.1) y} :=
    measurable_above (fun u : Profile => massRate u.2.1) (fun _ _ => y)
      (measurable_rate (q := fun u : Profile => u.2.1) (measurable_fst.comp measurable_snd))
      (fun _ => measurable_const)
  have h3 : MeasurableSet {u : Profile | Upper (massRate u.2.1) z} :=
    measurable_above (fun _ _ => z) (fun u : Profile => massRate u.2.1)
      (fun _ => measurable_const)
      (measurable_rate (q := fun u : Profile => u.2.1) (measurable_fst.comp measurable_snd))
  have hSeq : S = ({u : Profile | Lower (massRate u.1) x}ᶜ ∪
      {u : Profile | Lower (massRate u.2.1) y}ᶜ) ∪
      {u : Profile | Upper (massRate u.2.1) z} := by
    ext u
    simp only [S, mem_union, mem_compl_iff, mem_setOf_eq]
    by_cases hx : Lower (massRate u.1) x <;>
      by_cases hy : Lower (massRate u.2.1) y <;> simp [hx, hy]
  have hS : MeasurableSet S := by
    rw [hSeq]
    exact (h1.compl.union h2.compl).union h3
  have htr : ∀ᵐ ω ∂draws P, frameMasses P b ω ∈ S :=
    slice_transfer setup b hb hbk S hS hc
  filter_upwards [htr, hq, hf] with ω hω hωq hωf
  exact hω hωq hωf

end NullSections
