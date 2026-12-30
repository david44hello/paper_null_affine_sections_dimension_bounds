-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gains
public import NullSections.ChainMatch
public import NullSections.DeepCost

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Fixed operations on subpower losses -/

namespace Slow

variable {J : ℕ → ℕ} {f g : ℕ → ℝ} {ι : Type*}

theorem one : Slow J (fun _ ↦ 1) := by
  intro ε hε
  refine Eventually.of_forall fun i ↦ ?_
  rw [abs_one]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (side_pos _) (side_le_one _) (neg_nonpos.mpr hε.le)

/-- No sign restriction on the base is needed for the absolute value bound. -/
theorem rpow (hf : Slow J f) {p : ℝ} (hp : 0 ≤ p) : Slow J (fun i ↦ f i ^ p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [Real.rpow_zero] using (one (J := J))
  intro ε hε
  filter_upwards [hf (ε / p) (div_pos hε hp)] with i hi
  refine (Real.abs_rpow_le_abs_rpow _ _).trans
    ((Real.rpow_le_rpow (abs_nonneg _) hi hp.le).trans_eq ?_)
  rw [← Real.rpow_mul (side_pos _).le, neg_mul, div_mul_cancel₀ _ hp.ne']

theorem pow (hf : Slow J f) (p : ℕ) : Slow J (fun i ↦ f i ^ p) := by
  simpa only [Real.rpow_natCast] using hf.rpow (Nat.cast_nonneg p)

theorem sum (hJ : Tendsto J atTop atTop) (t : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ a ∈ t, Slow J (u a)) : Slow J (fun i ↦ ∑ a ∈ t, u a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Slow.const hJ 0
  | @insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hu
    simpa only [Finset.sum_insert ha] using Slow.add hJ hu.1 (ih hu.2)

theorem prod (t : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ a ∈ t, Slow J (u a)) : Slow J (fun i ↦ ∏ a ∈ t, u a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (J := J))
  | @insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hu
    simpa only [Finset.prod_insert ha] using hu.1.mul (ih hu.2)

/-- Absorb the entire loss in any prescribed positive gap of exponents. -/
theorem absorb (hf : Slow J f) {a b : ℝ} (h : b < a) :
    ∀ᶠ i in atTop, |f i| * side (J i) ^ a ≤ side (J i) ^ b := by
  filter_upwards [hf _ (sub_pos.mpr h)] with i hi
  refine (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (side_pos _).le a)).trans_eq ?_
  rw [← Real.rpow_add (side_pos _), neg_sub, sub_add_cancel]

/-- The support factor from a ball covering can be combined with any other slow cost. -/
theorem support_cost (hf : Slow J f) (hJ : Tendsto J atTop atTop) {p : ℝ}
    (hp : 0 ≤ p) (hg : Slow J g) : Slow J (fun i ↦ (f i + 1) ^ p * g i) :=
  ((Slow.add hJ hf one).rpow hp).mul hg

end Slow

/-! ### Supports and masses of the actual restricted charts -/

namespace DeepChain

variable {k m j : ℕ} {s B M C z : ℝ} {R : ClassOf k m}

/-- The spatial set is unchanged by restriction. The extra unit also covers
moving charts whose specified radius is smaller than one. -/
theorem moving_support (r : DeepChain R z)
    (h : ∀ i, Moving j s B M C (r.n i) (r.P i)) :
    ∃ D : ℕ → ℝ, Slow r.level D ∧
      ∀ᶠ i in atTop, 1 ≤ D i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (D i) := by
  refine ⟨_, Slow.add r.tendsto_level (r.slow_original (-C)) Slow.one, ?_⟩
  refine Eventually.of_forall fun i ↦
    ⟨le_add_of_nonneg_left (Real.rpow_nonneg (side_pos _).le _), ?_⟩
  exact (h i).2.2.trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))

theorem large_support (r : DeepChain (largeProblems k m j s B M C) z) :
    ∃ D : ℕ → ℝ, Slow r.level D ∧
      ∀ᶠ i in atTop, 1 ≤ D i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (D i) :=
  r.moving_support fun i ↦ (r.admissible i).1

theorem fixed_support {P : Chart k m} (r : DeepChain (singleChart P) z)
    (hv : P.Valid j s B M) :
    ∃ D : ℕ → ℝ, Slow r.level D ∧
      ∀ᶠ i in atTop, 1 ≤ D i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (D i) := by
  obtain ⟨D, hD, hK⟩ := hv.compact.isBounded.subset_closedBall_lt 1 0
  refine ⟨_, Slow.const r.tendsto_level D, Eventually.of_forall fun i ↦ ⟨hD.le, ?_⟩⟩
  change (r.P i).K ⊆ Metric.closedBall 0 D
  rwa [show r.P i = P from r.admissible i]

variable (r : DeepChain R z)

theorem mass_pos (i : ℕ) : 0 < (r.Q i).mass := by
  rw [Q, Chart.cut_mass]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (side_pos _) _)).ne' (r.mass i).ne') (r.size i)

theorem mass_toReal_pos (i : ℕ) : 0 < (r.Q i).mass.toReal :=
  ENNReal.toReal_pos (r.mass_pos i).ne' (measure_ne_top (r.Q i).joint _)

theorem slow_inv_mass (h : PolynomialFloor R) :
    Slow r.level (fun i ↦ ((r.Q i).mass.toReal)⁻¹) := by
  obtain ⟨c, _, hc⟩ := r.mass_floor h
  apply (r.slow_original (-c)).mono
  filter_upwards [hc] with i hi
  rw [abs_of_pos (inv_pos.mpr (r.mass_toReal_pos i)),
    abs_of_pos (Real.rpow_pos_of_pos (side_pos _) _), Real.rpow_neg (side_pos _).le,
    Q, Chart.cut_mass]
  exact inv_anti₀ (Real.rpow_pos_of_pos (side_pos _) _) hi

/-- At the deep scale every fixed positive power is eventually a mass floor. -/
theorem eventually_mass_ge (h : PolynomialFloor R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, side (r.level i) ^ ε ≤ (r.Q i).mass.toReal := by
  obtain ⟨c, _, hc⟩ := r.mass_floor h
  filter_upwards [hc, r.level_small hε c] with i hi hle
  rw [Q, Chart.cut_mass]
  exact hle.trans hi

/-- One constant works for all cuts, including the finite initial segment. -/
theorem uniform_mass_lower (h : PolynomialFloor R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c * side (r.level i) ^ ε ≤ (r.Q i).mass.toReal := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (r.eventually_mass_ge h hε)
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.range (N + 1))
    (fun i ↦ (r.Q i).mass.toReal) ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨min 1 (r.Q a).mass.toReal, lt_min one_pos (r.mass_toReal_pos a), fun i ↦ ?_⟩
  rcases le_total N i with hi | hi
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg (side_pos _).le _) (min_le_left _ _)).trans
      (hN i hi)
  exact (mul_le_of_le_one_right (le_min zero_le_one (r.mass_toReal_pos a).le)
    (Real.rpow_le_one (side_pos _).le (side_le_one _) hε.le)).trans
    ((min_le_right _ _).trans (ha i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))

/-- Restriction preserves the same chart constants and direction law. -/
theorem cut_common (H : Common R j s B M) :
    Common (fun i P ↦ P = r.Q i) j s B M := by
  refine ⟨H.pos, H.s_nonneg, ?_, ?_⟩
  · rintro i _ rfl
    exact (H.valid _ _ (r.admissible i)).cut (r.measurable i)
  rintro i _ rfl
  exact H.law (r.n i) (r.P i) (r.admissible i)

theorem valid (H : Common R j s B M) (i : ℕ) : (r.Q i).Valid j s B M :=
  (r.cut_common H).valid i _ rfl

theorem mass_le (H : Common R j s B M) (i : ℕ) : (r.Q i).mass ≤ ENNReal.ofReal (M * M) :=
  (r.cut_common H).mass (n := i) rfl

/-- With a common direction law, the individual bounds hold simultaneously
for all the cuts on one full-measure set of matrices. -/
theorem ae_cut_bounds (H : Common R j s B M) {ξ : Measure (Mat k m)}
    (hξ : ∀ i, (r.P i).ξ = ξ) :
    ∀ᵐ A ∂ξ, ∀ i, (r.Q i).σ A univ ≤ ENNReal.ofReal M ∧
      AllScaleBallBound ((r.Q i).σ A) s M := by
  refine ae_all_iff.mpr fun i ↦ ?_
  rw [← hξ i]
  exact (r.valid H i).bounded.and (r.valid H i).growth

theorem avg_growth (H : Common R j s B M) (i : ℕ) :
    AllScaleBallBound (r.Q i).avg s (M * M) := by
  have hlaw := ENNReal.toReal_le_of_le_ofReal H.pos.le ((r.cut_common H).law i _ rfl)
  intro t ht ht' x
  refine ((r.valid H i).avg_growth H.pos.le t ht ht' x).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlaw H.pos.le) (by positivity)

theorem avgBallSup_le (H : Common R j s B M) (i a : ℕ) :
    (r.Q i).avgBallSup a ≤ M * M * side a ^ s := by
  have h := mul_nonneg (mul_self_nonneg M) (Real.rpow_nonneg (side_pos a).le s)
  rw [← ENNReal.ofReal_le_ofReal_iff h, Chart.ofReal_avgBallSup]
  exact iSup_le (r.avg_growth H i _ (side_pos a) (side_le_one a))

/-! ### Combined support and normalization costs -/

/-- The support power, mass normalization, and remaining losses can all be
paid for out of the same arbitrarily small exponent gap. -/
theorem absorb_support_mass (h : PolynomialFloor R) {D K : ℕ → ℝ}
    (hD : Slow r.level D) (hK : Slow r.level K) {p q a b : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hab : b < a) :
    ∀ᶠ i in atTop, |(D i + 1) ^ p * K i| * side (r.level i) ^ a ≤
      side (r.level i) ^ b * (r.Q i).mass.toReal ^ q := by
  have hcost := (hD.support_cost r.tendsto_level hp hK).mul ((r.slow_inv_mass h).rpow hq)
  filter_upwards [hcost.absorb hab] with i hi
  have hm := r.mass_toReal_pos i
  have hmq := Real.rpow_pos_of_pos hm q
  rwa [abs_mul, Real.inv_rpow hm.le, abs_of_pos (inv_pos.mpr hmq),
    mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hmq] at hi

/-- After the support costs, even a mass-relative gain beats every fixed
power of the original side. -/
theorem absorb_support_original (h : PolynomialFloor R) {D K u : ℕ → ℝ}
    (hD : Slow r.level D) (hK : Slow r.level K) {p : ℝ} (hp : 0 ≤ p)
    (hu : PowerSmall r.level u) (A : ℝ) :
    ∀ᶠ i in atTop, |(D i + 1) ^ p * K i * u i| ≤
      side (r.n i) ^ A * (r.Q i).mass.toReal := by
  obtain ⟨c, hc, he⟩ := hu
  filter_upwards [he, r.absorb_support_mass h hD hK hp zero_le_one (half_lt_self hc),
    r.level_small (half_pos hc) A] with i hi hcost hside
  rw [Real.rpow_one] at hcost
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans
    (hcost.trans (mul_le_mul_of_nonneg_right hside ENNReal.toReal_nonneg))

/-! ### Simultaneous bounds on the record -/

/-- A loss that is slow already at the original scale remains slow at the deep scale. -/
theorem slow_level {f : ℕ → ℝ} (hf : Slow r.n f) : Slow r.level f := by
  apply (r.slow_original (-1)).mono
  filter_upwards [hf 1 one_pos] with i hi using hi.trans (le_abs_self _)

/-- The actual loss in the cross bound is subpower even at the original scale. -/
theorem slow_record : Slow r.n (fun i ↦ side (r.n i) ^ (-((r.b i : ℝ)⁻¹))) := by
  have hb : Tendsto (fun i ↦ (r.b i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp r.hb)
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with i hi
  rw [abs_of_pos (Real.rpow_pos_of_pos (side_pos _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _)
    (neg_le_neg (le_of_lt hi))

/-- A uniform positive lower bound before restriction suffices even for
slowness at the original scale. Apply `slow_level` to pass to the deep one. -/
theorem slow_inv_mass_of_uniform {w : ℝ} (hw : 0 < w)
    (hm : ∀ i, w ≤ (r.P i).mass.toReal) :
    Slow r.n (fun i ↦ ((r.Q i).mass.toReal)⁻¹) := by
  apply (r.slow_record.mul (Slow.const r.hn w⁻¹)).mono
  refine Eventually.of_forall fun i ↦ ?_
  have ht := Real.rpow_pos_of_pos (side_pos (r.n i)) ((r.b i : ℝ)⁻¹)
  have hle := ENNReal.toReal_mono (measure_ne_top (r.P i).joint _) (r.size i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at hle
  rw [abs_of_pos (inv_pos.mpr (r.mass_toReal_pos i)), Real.rpow_neg (side_pos _).le,
    ← mul_inv, abs_of_pos (inv_pos.mpr (mul_pos ht hw)), Q, Chart.cut_mass]
  exact inv_anti₀ (mul_pos ht hw) ((mul_le_mul_of_nonneg_left (hm i) ht.le).trans hle)

/-- The uncapped product bound uses the cross estimate just once. The same
factor works for all spatial depths through the end of the record and all
output depths, including depths beyond the record. -/
theorem mixed_record :
    ∃ K : ℕ → ℝ, Slow r.n K ∧ Slow r.level K ∧ ∀ i, 1 ≤ K i ∧
      ∀ a ≤ (r.b i * r.b i) * r.n i, ∀ n,
        (r.Q i).avgBallSup a * (r.Q i).outBallSup n ≤
          K i * side a ^ z * max 1 ((side n / side a) ^ (m : ℝ)) := by
  obtain ⟨C, hC, hmix⟩ := cut_ball_mul_le_of_cross_bound_mixed (k := k) (m := m)
  let L (i : ℕ) := side (r.n i) ^ (-((r.b i : ℝ)⁻¹))
  have hK : Slow r.n (fun i ↦ (C + 1) * L i) := (Slow.const r.hn _).mul r.slow_record
  refine ⟨_, hK, r.slow_level hK, fun i ↦ ?_⟩
  have hL : 1 ≤ L i := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (side_pos _) (side_le_one _) (neg_nonpos.mpr (by positivity))
  refine ⟨one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC.le) hL, ?_⟩
  intro a ha n
  have hF : 0 ≤ L i * side a ^ z :=
    mul_nonneg (zero_le_one.trans hL) (Real.rpow_nonneg (side_pos _).le _)
  have hmax : 0 ≤ max 1 ((side n / side a) ^ m) := zero_le_one.trans (le_max_left _ _)
  rw [Real.rpow_natCast, mul_assoc (C + 1) (L i)]
  refine (r.Q i).avgBallSup_mul_outBallSup_le a n
    (mul_nonneg (mul_nonneg (by positivity) hF) hmax) ?_
  intro A x u
  exact (hmix (r.P i) (r.measurable i) a _ hF
    (fun p hp q hq ↦ r.cross i p hp q hq a ha) (side n) (side_pos n).le A x u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hF) hmax)

/-- The loss is chosen before the fixed depth multiplier. -/
theorem mixed_record_levels :
    ∃ K : ℕ → ℝ, Slow r.level K ∧ ∀ L : ℕ, ∀ᶠ i in atTop, 1 ≤ K i ∧
      ∀ a ≤ L * r.level i, ∀ n,
        (r.Q i).avgBallSup a * (r.Q i).outBallSup n ≤
          K i * side a ^ z * max 1 ((side n / side a) ^ (m : ℝ)) := by
  obtain ⟨K, _, hK, h⟩ := r.mixed_record
  refine ⟨K, hK, fun L ↦ ?_⟩
  filter_upwards [r.hb.eventually (eventually_ge_atTop L)] with i hi
  have hlen : L * r.level i ≤ (r.b i * r.b i) * r.n i := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hi
  exact ⟨(h i).1, fun a ha ↦ (h i).2 a (ha.trans hlen)⟩

end DeepChain

end NullSections
