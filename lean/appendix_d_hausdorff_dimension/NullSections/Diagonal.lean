-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Deep
public import NullSections.Return

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {z α : ℝ} {R : ClassOf k m}

theorem gaussian_zero_of_mass_zero (Q : Chart k m) (h : Q.mass = 0) (i : ℕ) :
    Q.gaussian i = 0 := by
  have hz := gaussian_le_mass_mul_mass Q i
  change (∫⁻ A, ENNReal.ofReal (gaussSeq Q A i) ∂Q.ξ) ≤ _ at hz
  rw [← Q.gaussian_eq,h,mul_zero] at hz
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hz))
    (Q.gaussian_nonneg i)

theorem dop_zero_of_mass_zero (Q : Chart k m) (h : Q.mass = 0) (j i : ℕ) :
    KPlane.dop j Q.gaussian i = 0 := by
  induction j generalizing i with
  | zero => exact gaussian_zero_of_mass_zero Q h i
  | succ j ih => simp only [KPlane.dop, ih, mul_zero, sub_zero]

/-- If the uniform endpoint fails, choose a sequence of increasingly deep
records with arbitrarily small losses at the original scale. -/
theorem deficient_chain (h : ¬ Endpoints R z α) :
    ∃ A : ℝ, 0 < A ∧ ∃ r : DeepChain R z, ∀ i, ∃ j : ℕ, j < k+m ∧ 2*(j:ℝ) < α ∧
      side (r.n i) ^ A * ((r.P i).joint (r.S i)).toReal * side (r.level i) ^ (2*j) <
        |KPlane.dop j (r.Q i).gaussian (r.level i)| := by
  unfold Endpoints at h
  push Not at h
  obtain ⟨D,hD,A,hA,hbad⟩ := h
  let b := fun i : ℕ ↦ i+D
  have hb (i : ℕ) : 1 ≤ b i := by unfold b; omega
  have ex (i : ℕ) :
      ∃ n ≥ i, ∃ P : Chart k m, ∃ S : Set (Sample k m), ∃ hS : MeasurableSet S,
        R n P ∧ 0 < P.mass ∧
        ENNReal.ofReal (side n ^ ((b i:ℝ)⁻¹)) * P.mass ≤ P.joint S ∧
        Cross P S ((b i*b i)*n) (side n ^ (-((b i:ℝ)⁻¹))) z ∧
        ∃ j : ℕ, j < k+m ∧ 2*(j:ℝ) < α ∧
          side n ^ A * (P.joint S).toReal * side (b i*n) ^ (2*j) <
            |KPlane.dop j (P.cut S hS).gaussian (b i*n)| := by
    have hbD : D ≤ b i := Nat.le_add_left D i
    have hbb : b i ≤ b i*b i := Nat.le_mul_of_pos_left _ (hb i)
    have hη : 0 < (b i:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hb i)
    have hfreq := hbad (b i*b i) (hbD.trans hbb) _ hη
    obtain ⟨n,hin,P,hp,S,hS,hsize,hcross,hfail⟩ := frequently_atTop.mp hfreq i
    obtain ⟨j,hj,hα,hl⟩ := hfail (b i*n) (Nat.mul_le_mul_right n hbD)
      (Nat.mul_le_mul_right n hbb)
    refine ⟨n,hin,P,S,hS,hp,?_,hsize,hcross,j,hj,hα,hl⟩
    by_contra! hz
    have hm : (P.cut S hS).mass = 0 := by
      rw [P.cut_mass]
      exact nonpos_iff_eq_zero.mp ((measure_mono (subset_univ _)).trans hz)
    rw [dop_zero_of_mass_zero _ hm,abs_zero] at hl
    have hr := side_pos n
    have ht := side_pos (b i*n)
    exact hl.not_ge (by positivity)
  choose n hn P S hS hR hp hm hc bad using ex
  have htn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have htb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_add_right i D) tendsto_id
  exact ⟨A,hA,⟨n,b,P,S,htn,htb,hR,hS,hp,hm,hc⟩,bad⟩

/-- The gain may depend on the sequence. No numerical lower bound on it
is needed to deduce uniformity at every prescribed finite depth. -/
theorem DeepGain.endpoints (h : DeepGain R z α) (hf : PolynomialFloor R) :
    Endpoints R z α := by
  by_contra hbad
  obtain ⟨A,_,r,hfail⟩ := deficient_chain hbad
  obtain ⟨c,hc,hgain⟩ := h r
  obtain ⟨d,_,hfloor⟩ := r.mass_floor hf
  obtain ⟨i,hi,hsmall,hbound⟩ := (hgain.and ((r.level_small hc (A+d)).and hfloor)).exists
  obtain ⟨j,hj,hα,hl⟩ := hfail i
  rw [Real.rpow_add (side_pos _)] at hsmall
  have hr := side_pos (r.n i)
  have ht := side_pos (r.level i)
  exact hl.not_ge ((hi j hj hα).trans (mul_le_mul_of_nonneg_right
    (hsmall.trans (mul_le_mul_of_nonneg_left hbound (by positivity))) (by positivity)))

end NullSections
