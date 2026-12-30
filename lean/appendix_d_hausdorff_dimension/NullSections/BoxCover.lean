-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LocalTrace
public import NullSections.MinorCount
public import NullSections.InverseCover

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.MinorCount

open LocalTrace (testBox mem_testBox_iff)

/-! ### Sample mass of the physical boxes of the local trace

Subdivide only the output cube. Each output ball gives one sheared box with
unchanged matrix half-width. This preserves the gain from the retained minor.
-/

variable {k m n h : ℕ} {Q : Chart k m} {θ D N R H K : ℝ}
  {S : Set (Tests k m)} {y : E k}

/-- Cost of covering an output cube by balls of its half-width. -/
def outputCoverCost (m : ℕ) : ℝ := (2 * (Real.sqrt m + 1) + 1) ^ m

theorem outputCoverCost_pos (m : ℕ) : 0 < outputCoverCost m := by
  unfold outputCoverCost
  positivity

theorem output_box_cover (u : E m) {t : ℝ} (ht : 0 < t) :
    BallCover {v : E m | ∀ i, |v i - u i| ≤ t} t (outputCoverCost m) := by
  have ha : 0 < Real.sqrt m + 1 := by positivity
  let r := t / (Real.sqrt m + 1)
  have hr : 0 < r := div_pos ht ha
  apply (BallCover.of_grid (fun _ ↦ ()) (fun v : E m ↦ fun i ↦ v i) (fun i ↦ u i)
    hr ht.le (fun _ hv ↦ hv) ?_).mono
  · have he : 2 * t / r = 2 * (Real.sqrt m + 1) := by unfold r; field_simp
    simp [he, outputCoverCost]
  · intro v _ w _ _ hvw
    have hs : ∑ i : Fin m, ‖(v - w) i‖ ^ 2 ≤ ∑ _i : Fin m, r ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs]
      exact hvw i
    calc
      dist v w ≤ Real.sqrt m * r := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simpa [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt hs
      _ ≤ (Real.sqrt m + 1) * r := by gcongr; linarith
      _ = t := mul_div_cancel₀ t ha.ne'

/-- Combine the covers over output balls while keeping the same matrix center. -/
theorem testBox_cover (hR : 0 < R) (hH : H = side n / R)
    (hc : ∀ a : Tests k m, BallCover (S ∩ shearBox y a H (side n)) (side n) K)
    (p : Tests k m) :
    BallCover (S ∩ shear y ⁻¹' testBox R n p) (side n) (outputCoverCost m * K) := by
  classical
  obtain ⟨F, hF, hcov⟩ := output_box_cover p.2 (side_pos n)
  choose G hG hsub using fun u : E m ↦ hc (p.1, u)
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans (hG p.2)
  refine ⟨F.biUnion G, ?_, ?_⟩
  · calc
      _ ≤ ((∑ u ∈ F, (G u).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ u ∈ F, ((G u).card : ℝ) := by simp
      _ ≤ ∑ _u ∈ F, K := Finset.sum_le_sum fun u _ ↦ hG u
      _ = (F.card : ℝ) * K := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hF hK
  · rintro x ⟨hx, hxbox⟩
    obtain ⟨hA, hv⟩ := (mem_testBox_iff R n p (shear y x)).mp hxbox
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hcov hv)
    have hxA : (shear y x).1 ∈ Metric.closedBall p.1 H := by
      rw [Metric.mem_closedBall, dist_eq_norm, hH]
      refine (Matrix.norm_le_iff (div_pos (side_pos n) hR).le).mpr fun i j ↦ ?_
      rw [Real.norm_eq_abs]
      exact hA i j
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hsub u ⟨hx, hxA, hxu⟩)
    exact mem_iUnion₂.mpr ⟨z, Finset.mem_biUnion.mpr ⟨u, hu, hz⟩, hxz⟩

/-- Normalize by the full volume of the physical rectangle. For a supplied
cover the estimate works for every positive R, including the thin matrix
boxes used below. No measurability of S is needed. -/
theorem ScaleBound.testBox_mass_le (b : ScaleBound Q θ D (side n) N)
    (hR : 0 < R) (hH : H = side n / R)
    (hc : ∀ a : Tests k m, BallCover (S ∩ shearBox y a H (side n)) (side n)
      (K * (H / side n) ^ ((m : ℝ) * k - h))) (p : Tests k m) :
    Q.tests (S ∩ shear y ⁻¹' testBox R n p) ≤
      ENNReal.ofReal (outputCoverCost m * K * D * R ^ h * side n ^ (-(m : ℝ) - θ) * N *
        ((2 * H) ^ (m * k) * (2 * side n) ^ m)) := by
  have ht := b.pos
  have hHp : 0 < H := hH.symm ▸ div_pos ht hR
  have hcov := testBox_cover hR hH hc p
  rw [← mul_assoc] at hcov
  have hratio := b.shear_ratio_le hR hH hcov
  have hvol : 0 < H ^ (m * k) * side n ^ m := by positivity
  have hfac := (div_nonneg ENNReal.toReal_nonneg hvol.le).trans hratio
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q.tests _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((div_le_iff₀ hvol).mp hratio).trans (mul_le_mul_of_nonneg_left ?_ hfac)
  gcongr <;> linarith

/-- For small R the uniform expansion cover gives a gain of R to the
power h, with the same polynomial loss in C for all centers. -/
theorem ScaleBound.testBox_mass_of_expansion (b : ScaleBound Q θ D (side n) N)
    {L : Retained k m h} {σ : Fin (h + 1) ≃ L.Selected} {B C ε α Y : ℝ}
    (e : L.Expansion σ S C ε α) (hB : 0 ≤ B) (hS : S ⊆ Metric.closedBall 0 B)
    (hε : ε ≤ side n) (hy : ‖y‖ ≤ Y) (hR : 0 < R) (hR₁ : R ≤ 1) (p : Tests k m) :
    Q.tests (S ∩ shear y ⁻¹' testBox R n p) ≤
      ENNReal.ofReal (outputCoverCost m *
        (L.coverCost B α (3 ^ L.entries.card) (3 + k * Y) * C ^ Retained.coverDegree k m α) *
        D * R ^ h * side n ^ (-(m : ℝ) - θ) * N *
        ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m)) := by
  have htH : side n ≤ side n / R :=
    (le_div_iff₀ hR).mpr (mul_le_of_le_one_right b.pos.le hR₁)
  exact b.testBox_mass_le hR rfl (e.shear_cover_uniform hB hS hε b.pos htH hy) p

theorem shear_zero : shear (0 : E k) = (id : Tests k m → Tests k m) := by
  funext x
  simp [shear]

/-- For R at least one the matrix half-width is at most the ball radius.
Each unsheared product of a matrix box and an output ball fits in one
joint ball. In the normalized count this corresponds to K = R^(m*k). -/
theorem ScaleBound.testBox_mass_large (b : ScaleBound Q θ D (side n) N)
    (hR : 1 ≤ R) (p : Tests k m) :
    Q.tests (testBox R n p) ≤
      ENNReal.ofReal (outputCoverCost m * R ^ (m * k) * D * side n ^ (-(m : ℝ) - θ) * N *
        ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m)) := by
  classical
  have ht := b.pos
  have hRp := zero_lt_one.trans_le hR
  have hc (a : Tests k m) :
      BallCover (univ ∩ shearBox (0 : E k) a (side n / R) (side n)) (side n)
        (R ^ (m * k) * (side n / R / side n) ^ ((m : ℝ) * k - (0 : ℕ))) := by
    rw [shearBox, shear_zero, preimage_id, univ_inter]
    refine ⟨{a}, ?_, ?_⟩
    · have he : side n / R / side n = R⁻¹ := by field_simp
      rw [he, Nat.cast_zero, sub_zero, ← Nat.cast_mul, Real.rpow_natCast, ← mul_pow,
        mul_inv_cancel₀ hRp.ne']
      simp
    · intro x hx
      refine mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self _, ?_⟩
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (hx.1.trans (div_le_self ht.le hR)) hx.2
  simpa only [shear_zero, preimage_id, univ_inter, pow_zero, mul_one] using
    b.testBox_mass_le (h := 0) hRp rfl hc p

end NullSections.MinorCount
