-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlagShear
public import NullSections.Reductions

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.SliceEnergy

/-! ### Compact domains and energy for the enlarged graph chart -/

variable {k m q j : ℕ} {s B M θ : ℝ} {P : Chart k m}

attribute [local instance] matrixLaw_isFinite

/-- Writing the box as an image of a product interval also covers negative radii
and empty index types. -/
theorem compact_matBox (k m : ℕ) (B : ℝ) : IsCompact (matBox k m B) := by
  let S := Icc (fun (_ : Fin m) (_ : Fin k) ↦ -B) (fun _ _ ↦ B)
  have he : matBox k m B = Matrix.of '' S := by
    ext A
    constructor
    · intro hA
      exact ⟨fun i l ↦ A i l, ⟨fun i l ↦ (abs_le.mp (hA i l)).1,
        fun i l ↦ (abs_le.mp (hA i l)).2⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩ i l
      exact abs_le.mpr ⟨ha.1 i l, ha.2 i l⟩
  rw [he]
  exact (isCompact_Icc : IsCompact S).image continuous_id.matrixOf

theorem ae_mem (hP : P.Valid j s B M) (q : ℕ) :
    ∀ᵐ x ∂P.ξ.prod (matrixLaw q m (1/2)),
      x ∈ matBox k m B ×ˢ matBox q m (1/2) := by
  have hA : ∀ᵐ A ∂P.ξ, A ∈ matBox k m B := ae_iff.mpr hP.chart
  have hU : ∀ᵐ U ∂matrixLaw q m (1/2), U ∈ matBox q m (1/2) :=
    ae_iff.mpr (matrixLaw_compl_matBox _ _ _)
  exact (Measure.quasiMeasurePreserving_fst.ae hA).and
    (Measure.quasiMeasurePreserving_snd.ae hU)

theorem support_subset (hP : P.Valid j s B M) (q : ℕ) :
    (P.ξ.prod (matrixLaw q m (1/2))).support ⊆ matBox k m B ×ˢ matBox q m (1/2) :=
  Measure.support_subset_of_isClosed
    ((compact_matBox _ _ _).prod (compact_matBox _ _ _)).isClosed (ae_mem hP q)

/-- The same enlarged box works for every auxiliary matrix C. -/
theorem sub_mul_mem_matBox {A : Mat k m} {U : Mat q m} {C : Mat k q}
    (hA : A ∈ matBox k m B) (hC : C ∈ matBox k q (1/2)) (hU : U ∈ matBox q m (1/2)) :
    A - U * C ∈ matBox k m (B + q) :=
  FlagShear.sub_mul_mem_matBox hA (fun i l ↦ (hC i l).trans (by norm_num))
    (fun i l ↦ (hU i l).trans (by norm_num))

theorem ae_sub_mul_mem_matBox (hP : P.Valid j s B M) (q : ℕ) :
    ∀ᵐ x ∂P.ξ.prod (matrixLaw q m (1/2)), ∀ C : Mat k q, C ∈ matBox k q (1/2) →
      x.1 - (x.2 * C : Mat k m) ∈ matBox k m (B + q) := by
  filter_upwards [ae_mem hP q] with x hx
  exact fun _ hC ↦ sub_mul_mem_matBox hx.1 hC hx.2

-- Use the topology induced by the entrywise norm in the Haar translation formula.
private local instance matBorel {k m : ℕ} :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

private local instance matHaar {k m : ℕ} :
    @Measure.IsAddHaarMeasure (Mat k m)
      (inferInstance : NormedAddCommGroup (Mat k m)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume k m) :=
  matrixVolume_isAddHaarMeasure k m

/-- A ball in the entrywise sup norm has side length twice its radius.
Restriction to any chart box can only decrease its mass. -/
theorem matrixLaw_ball_bound (q m : ℕ) (R : ℝ) :
    AllScaleBallBound (matrixLaw q m R) ((m : ℝ) * q) (2 ^ (m * q)) := by
  intro r hr _ U
  have he : Metric.closedBall (0 : Mat q m) r = matBox q m r := by
    ext A
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hr.le]
    rfl
  calc
    _ ≤ matrixVolume q m (Metric.closedBall U r) := Measure.restrict_le_self _
    _ = matrixLaw q m r univ := by
      rw [Measure.addHaar_closedBall_center, he, matrixLaw, Measure.restrict_apply_univ]
    _ = _ := by
      rw [FlagShear.matrixLaw_univ, ← Nat.cast_mul, Real.rpow_natCast,
        ← mul_pow, ENNReal.ofReal_pow (by positivity)]

/-- The independent matrix factor adds mq to the direction exponent. -/
theorem prod_ball_bound {u D : ℝ} (hD : 0 < D) (hg : AllScaleBallBound P.ξ u D) (q : ℕ) :
    AllScaleBallBound (P.ξ.prod (matrixLaw q m (1/2))) (u + (m : ℝ) * q)
      (D * 2 ^ (m * q)) := by
  rintro r hr hr1 ⟨A, U⟩
  rw [← closedBall_prod_same, Measure.prod_prod]
  refine (mul_le_mul' (hg r hr hr1 A) (matrixLaw_ball_bound q m _ r hr hr1 U)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D * r ^ u), Real.rpow_add hr]
  congr 1
  ring

/-! ### From ball growth to energy

Specialize the ball series argument of `FlagEnergy` to unscaled radii and a bound
at every center. -/

/-- The term for the smallest ball containing `y` bounds the kernel inside the unit ball.
On the diagonal the series diverges, so the bound holds there as well. -/
private theorem edist_rpow_le_ball_series {X : Type*} [MetricSpace X] (x y : X)
    {d q : ℝ} (hd : 0 < d) (hq : 0 < q) (hq1 : q < 1) :
    edist x y ^ (-d) ≤ ENNReal.ofReal (q ^ (-d)) +
      ∑' n : ℕ, (Metric.closedBall x (q ^ n)).indicator
        (fun _ ↦ ENNReal.ofReal (q ^ (-d) * (q ^ n) ^ (-d))) y := by
  let K := q ^ (-d)
  let f (n : ℕ) := (Metric.closedBall x (q ^ n)).indicator
    (fun _ ↦ ENNReal.ofReal (K * (q ^ n) ^ (-d))) y
  change edist x y ^ (-d) ≤ ENNReal.ofReal K + ∑' n, f n
  by_cases hxy : x = y
  · have hK : 0 < K := Real.rpow_pos_of_pos hq _
    have htop : (∑' n, f n) = ⊤ := by
      apply top_unique
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ENNReal.ofReal_pos.mpr hK).ne']
      apply tsum_le_tsum
      intro n
      have hy : y ∈ Metric.closedBall x (q ^ n) := by
        rw [Metric.mem_closedBall, hxy, dist_self]
        positivity
      dsimp only [f]
      rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hK.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (pow_pos hq n)
          (pow_le_one₀ hq.le hq1.le) (neg_nonpos.mpr hd.le)))
    rw [htop, add_top]
    exact le_top
  have hpos := dist_pos.mpr hxy
  rw [edist_dist, ENNReal.ofReal_rpow_of_pos hpos]
  by_cases hnear : dist x y ≤ 1
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hpos hnear hq hq1
    have hy : y ∈ Metric.closedBall x (q ^ n) := by
      rw [Metric.mem_closedBall, dist_comm]
      exact hn'
    have hlow : q * q ^ n ≤ dist x y := by
      rw [← pow_succ']
      exact hn.le
    refine le_trans ?_ (le_trans (le_tsum f n) le_add_self)
    dsimp only [f, K]
    rw [indicator_of_mem hy, ← Real.mul_rpow hq.le (pow_pos hq n).le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr hd.le))
  · have hlow : q ≤ dist x y := hq1.le.trans (le_of_not_ge hnear)
    exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hq hlow (neg_nonpos.mpr hd.le))).trans
        le_self_add

/-- The gap between the two exponents gives a convergent geometric series. -/
private theorem energy_lt_top_of_ball_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {d u D : ℝ} (hd : 0 < d) (hu : d < u) (hD : 0 < D) (hball : AllScaleBallBound μ u D) :
    (∫⁻ x, ∫⁻ y, edist x y ^ (-d) ∂μ ∂μ) < ⊤ := by
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  let K := q ^ (-d)
  have hK : 0 < K := Real.rpow_pos_of_pos hq _
  let w (n : ℕ) := ENNReal.ofReal (K * (q ^ n) ^ (-d))
  let M := ∑' n : ℕ, w n * ENNReal.ofReal (D * (q ^ n) ^ u)
  have hM : M < ⊤ := by
    calc M = ∑' n : ℕ, ENNReal.ofReal (K * D) * ENNReal.ofReal (q ^ (u - d)) ^ n := by
          apply tsum_congr
          intro n
          dsimp only [w]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K * (q ^ n) ^ (-d)),
            ← ENNReal.ofReal_pow (by positivity : 0 ≤ q ^ (u - d)),
            ← ENNReal.ofReal_mul (mul_pos hK hD).le, ← Real.rpow_mul_natCast hq.le,
            mul_comm (u - d), Real.rpow_natCast_mul hq.le, Real.rpow_sub (pow_pos hq n),
            Real.rpow_neg (pow_pos hq n).le]
          congr 1
          ring
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr
            (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one hq.le hq1 (sub_pos.mpr hu))))
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal K * μ univ + M ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      let f (n : ℕ) := (Metric.closedBall x (q ^ n)).indicator (fun _ ↦ w n)
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal K + ∑' n, f n y ∂μ :=
          lintegral_mono fun y ↦ edist_rpow_le_ball_series x y hd hq hq1
        _ = ENNReal.ofReal K * μ univ + ∑' n, ∫⁻ y, f n y ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum]
          exact fun n ↦
            (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
        _ ≤ ENNReal.ofReal K * μ univ + M := by
          refine add_le_add le_rfl (tsum_le_tsum fun n ↦ ?_)
          dsimp only [f]
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
          exact mul_le_mul' le_rfl (hball _ (pow_pos hq n) (pow_le_one₀ hq.le hq1.le) x)
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _), hM⟩) (measure_lt_top μ _)

/-- The energy required in Hong–Liang–Shen (3.7) for the enlarged graph chart. -/
theorem energy (hm : 1 ≤ m) (hθq : θ < q) (hg : DirectionGrowth P θ) :
    let ν := P.ξ.prod (matrixLaw q m (1/2))
    (∫⁻ x, ∫⁻ y, edist x y ^ (-((m : ℝ) * (k + q : ℝ) - θ)) ∂ν ∂ν) < ⊤ := by
  obtain ⟨u, D, hu, hD, hball⟩ := hg
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ) * (k + q : ℝ) - θ := by
    apply sub_pos.mpr
    exact (hθq.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg k))).trans_le
      (le_mul_of_one_le_left (by positivity) hm')
  exact energy_lt_top_of_ball_bound _ hd (by linarith only [hu]) (by positivity)
    (prod_ball_bound (P := P) hD hball q)

/-- The paired law is finite, carried by the compact product box, and has finite
energy at exponent m(k+q)−θ. Only m ≥ 1 and θ < q are needed for positivity. -/
theorem input (hm : 1 ≤ m) (hθq : θ < q) (hP : P.Valid j s B M) (hg : DirectionGrowth P θ) :
    let ν := P.ξ.prod (matrixLaw q m (1/2))
    let S := matBox k m B ×ˢ matBox q m (1/2)
    IsCompact S ∧ ν Sᶜ = 0 ∧ IsFiniteMeasure ν ∧
      (∫⁻ x, ∫⁻ y, edist x y ^ (-((m : ℝ) * (k + q : ℝ) - θ)) ∂ν ∂ν) < ⊤ :=
  ⟨(compact_matBox _ _ _).prod (compact_matBox _ _ _), ae_iff.mp (ae_mem hP q),
    inferInstance, energy hm hθq hg⟩

end NullSections.SliceEnergy
