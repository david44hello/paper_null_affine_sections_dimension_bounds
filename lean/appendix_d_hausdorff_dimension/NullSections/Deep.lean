-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Endpoints

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {z α : ℝ} {R : ClassOf k m}

/-- Records with polynomially controlled spatial support and inverse mass.
The estimates below are needed only on charts satisfying the common assumptions. -/
def PolynomialFloor (R : ClassOf k m) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, ∀ P, R n P → 0 < P.mass →
    ENNReal.ofReal (side n ^ c) ≤ P.mass

/-- One diagonal choice of records. The level gap b grows without bound.
The spatial and output cells inside a record may have very different masses. -/
structure DeepChain (R : ClassOf k m) (z : ℝ) where
  n : ℕ → ℕ
  b : ℕ → ℕ
  P : ℕ → Chart k m
  S : ℕ → Set (Sample k m)
  hn : Tendsto n atTop atTop
  hb : Tendsto b atTop atTop
  admissible : ∀ i, R (n i) (P i)
  measurable : ∀ i, MeasurableSet (S i)
  mass : ∀ i, 0 < (P i).mass
  size : ∀ i, ENNReal.ofReal (side (n i) ^ ((b i : ℝ)⁻¹)) * (P i).mass ≤ (P i).joint (S i)
  cross : ∀ i, Cross (P i) (S i) ((b i * b i) * n i)
    (side (n i) ^ (-((b i : ℝ)⁻¹))) z

namespace DeepChain

def level (r : DeepChain R z) (i : ℕ) := r.b i * r.n i
def Q (r : DeepChain R z) (i : ℕ) := (r.P i).cut (r.S i) (r.measurable i)

theorem side_level (r : DeepChain R z) (i : ℕ) : side (r.level i) = side (r.n i) ^ (r.b i : ℝ) := by
  rw [Real.rpow_natCast, level, Nat.mul_comm]
  simp only [side, zpow_neg, zpow_natCast, pow_mul, inv_pow]

theorem tendsto_level (r : DeepChain R z) : Tendsto r.level atTop atTop := by
  apply tendsto_atTop_mono' _ _ r.hn
  filter_upwards [r.hb.eventually (eventually_ge_atTop 1)] with i hi
  exact Nat.le_mul_of_pos_left _ hi

theorem level_small (r : DeepChain R z) {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ i in atTop, side (r.level i) ^ c ≤ side (r.n i) ^ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A/c)
  filter_upwards [r.hb.eventually (eventually_ge_atTop N)] with i hi
  rw [r.side_level, ← Real.rpow_mul (side_pos _).le]
  exact Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _)
    ((div_le_iff₀ hc).mp (hN.le.trans (Nat.cast_le.mpr hi)))

theorem mass_floor (r : DeepChain R z) (h : PolynomialFloor R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      side (r.n i) ^ c ≤ ((r.P i).joint (r.S i)).toReal := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨1+c,by positivity,?_⟩
  filter_upwards [r.hn.eventually h, r.hb.eventually (eventually_ge_atTop 1)] with i hi hb
  have hbi : (r.b i:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  have hn := side_pos (r.n i)
  have hmul := (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hn (side_le_one _) hbi))
    (hi _ (r.admissible i) (r.mass i))).trans (r.size i)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn] at hmul
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmul

end DeepChain

/-- A positive power at the deeper scale, uniform over the finitely many required orders. -/
def DeepGain (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ r : DeepChain R z, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    ∀ j : ℕ, j < k+m → 2*(j:ℝ) < α →
      |KPlane.dop j (r.Q i).gaussian (r.level i)| ≤
        side (r.level i) ^ c * side (r.level i) ^ (2*j)

theorem large_floor (k m j : ℕ) (s B M : ℝ) {C : ℝ} (hc : 1 ≤ C) :
    PolynomialFloor (largeProblems k m j s B M C) :=
  ⟨C+1,by linarith,Eventually.of_forall fun _ _ h _ ↦ h.2⟩

theorem fixed_floor (P : Chart k m) : PolynomialFloor (singleChart P) := by
  refine ⟨1, zero_le_one, ?_⟩
  by_cases hm : 0 < P.mass
  · have hp := ENNReal.toReal_pos hm.ne' (measure_ne_top P.joint _)
    filter_upwards [tendsto_side.eventually (gt_mem_nhds hp)] with n hn Q he _
    change Q = P at he
    rw [he,Real.rpow_one]
    exact (ENNReal.ofReal_le_ofReal (le_of_lt hn)).trans ENNReal.ofReal_toReal_le
  exact Eventually.of_forall fun _ _ he hp ↦ False.elim (hm (he ▸ hp))

end NullSections
