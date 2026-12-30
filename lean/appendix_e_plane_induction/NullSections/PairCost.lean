-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.SphereCap
public import NullSections.ShellCost
public import NullSections.PairGeometry
public import NullSections.Horizontal
public import NullSections.ShellSum
public import NullSections.HyperMeasure

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open ProbabilityTheory in
/-- Pairs of points in the same individual measure, with the matrix. -/
private def pc_pairs {k m : ℕ} (P : Chart k m) : Measure (Mat k m × (Z k m × Z k m)) :=
  P.ξ ⊗ₘ (P.σ ×ₖ P.σ)

variable {k m b j : ℕ} {s B M : ℝ} {P : Chart k m}

private instance pc_pairs_finite (P : Chart k m) : IsFiniteMeasure (pc_pairs P) := by
  unfold pc_pairs
  infer_instance

private theorem pc_pairs_apply (P : Chart k m) {S : Set (Mat k m × (Z k m × Z k m))}
    (hS : MeasurableSet S) :
    pc_pairs P S = ∫⁻ A, ((P.σ A).prod (P.σ A)) (Prod.mk A ⁻¹' S) ∂P.ξ := by
  rw [pc_pairs, Measure.compProd_apply hS]
  simp_rw [ProbabilityTheory.Kernel.prod_apply]

/-- Almost every pair lies in the chart and in the compact set. -/
private theorem pc_pairs_ae (hv : P.Valid j s B M) :
    ∀ᵐ x ∂pc_pairs P, x.1 ∈ matBox k m B ∧ x.2.1 ∈ P.K ∧ x.2.2 ∈ P.K := by
  have hK := hv.compact.measurableSet
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · exact (measurable_fst (measurableSet_matBox k m B)).inter
      ((measurable_snd.fst hK).inter (measurable_snd.snd hK))
  · have hbox : ∀ᵐ A ∂P.ξ, A ∈ matBox k m B := ae_iff.mpr hv.chart
    filter_upwards [hbox, hv.onK] with A hA hAK
    rw [ProbabilityTheory.Kernel.prod_apply]
    have h : ∀ᵐ x ∂P.σ A, x ∈ P.K := ae_iff.mpr hAK
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p h1 h2
    exact ⟨hA, h1, h2⟩

/-- Close pairs, for all radii. -/
private theorem pc_near (hs : 0 < s) (hM : 0 < M) (hv : P.Valid j s B M) {ρ : ℝ} (hρ : 0 < ρ) :
    pc_pairs P {x | dist x.2.1 x.2.2 ≤ ρ} ≤
      ENNReal.ofReal (M*ρ^s * M * (P.ξ univ).toReal) := by
  have hm : MeasurableSet {x : Mat k m × (Z k m × Z k m) | dist x.2.1 x.2.2 ≤ ρ} :=
    measurableSet_le (measurable_snd.fst.dist measurable_snd.snd) measurable_const
  rw [pc_pairs_apply P hm]
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal (M*ρ^s * M) ∂P.ξ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hv.bounded, hv.growth] with A h1 h2
      rw [Measure.prod_apply (measurable_prodMk_left hm)]
      calc
        _ ≤ ∫⁻ _x, ENNReal.ofReal (M*ρ^s) ∂P.σ A := by
          refine lintegral_mono fun x => ?_
          have hsub : Prod.mk x ⁻¹' (Prod.mk A ⁻¹'
              {x : Mat k m × (Z k m × Z k m) | dist x.2.1 x.2.2 ≤ ρ}) ⊆
              Metric.closedBall x ρ := by
            intro y hy
            rw [Metric.mem_closedBall, dist_comm]
            exact hy
          refine (measure_mono hsub).trans ?_
          rcases le_total ρ 1 with h | h
          · exact h2 ρ hρ h x
          · exact (measure_mono (subset_univ _)).trans (h1.trans (ENNReal.ofReal_le_ofReal
              (le_mul_of_one_le_right hM.le (Real.one_le_rpow h hs.le))))
        _ ≤ _ := by
          rw [lintegral_const, ENNReal.ofReal_mul (p := M*ρ^s) (by positivity)]
          gcongr
    _ = _ := by
      rw [lintegral_const, ENNReal.ofReal_mul (p := M*ρ^s*M) (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The power of the shell radius that survives after both gains. -/
private theorem pc_shell_power (hs : 0 < s) (m b n N i : ℕ) (hi : i ≤ n+N) :
    (((2:ℝ)^i)⁻¹)^b * (((2:ℝ)^i)^(-(m:ℝ)) * (2^i*side n)^s) ≤
      ((2:ℝ)^N)^s * side n^(min s ((m:ℝ)+b)) := by
  have hr := side_pos n
  have hr1 := side_le_one n
  have hD : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hD0 : (0:ℝ) < 2^i := by positivity
  have hN : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hDr : (2:ℝ)^i*side n ≤ 2^N := by
    rw [side, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (((2:ℝ)^i)⁻¹)^b * (((2:ℝ)^i)^(-(m:ℝ)) * (2^i*side n)^s) =
      ((2:ℝ)^i)^(s-((m:ℝ)+b)) * side n^s := by
    rw [Real.mul_rpow hD0.le hr.le, inv_pow, ← Real.rpow_natCast ((2:ℝ)^i) b,
      ← Real.rpow_neg hD0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hD0,
      ← Real.rpow_add hD0]
    congr 2
    ring
  rw [e1]
  rcases le_total s ((m:ℝ)+b) with h | h
  · rw [min_eq_left h]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)).trans
      (Real.one_le_rpow hN hs.le)
  · rw [min_eq_right h]
    have e2 : side n^s = side n^(s-((m:ℝ)+b)) * side n^((m:ℝ)+b) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [e2, ← mul_assoc, ← Real.mul_rpow hD0.le hr.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow (by positivity) hDr (by linarith)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hN (by
      have : (0:ℝ) ≤ (m:ℝ)+b := by positivity
      linarith)

/-! The event and its shells at a fixed normal. -/

private abbrev pc_X (k m : ℕ) := Mat k m × (Z k m × Z k m)

/-- One shell of displacements, as in `shell_cost`. -/
private def pc_Q (P : Chart k m) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ) (a δ c : ℝ) (i : ℕ) :
    Set (pc_X k m) :=
  {x | ENNReal.ofReal a ≤ hyperMass P V n (x.1,x.2.1) ∧
      ENNReal.ofReal a ≤ hyperMass P V n (x.1,x.2.2) ∧
      ‖PA x.1 x.2.2 - PA x.1 x.2.1‖ ≤ c*side n ∧
      side n*2^i ≤ ‖x.2.2.1-x.2.1.1‖ ∧ dist x.2.1 x.2.2 ≤ c*(2^i*side n) ∧
      δ*‖x.2.2.1-x.2.1.1‖ ≤ |inner ℝ (normal hk V) (x.2.2.1-x.2.1.1)|}

/-- The event of `pairCost`, with the frame. -/
private def pc_E (P : Chart k m) (hb : b ≤ k) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ) (a δ R : ℝ) :
    Set (Ortho k × pc_X k m) :=
  {z | ENNReal.ofReal a ≤ hyperMass P V n (z.2.1,z.2.2.1) ∧
      ENNReal.ofReal a ≤ hyperMass P V n (z.2.1,z.2.2.2) ∧
      dist (proj hb z.2.1 z.1 z.2.2.1) (proj hb z.2.1 z.1 z.2.2.2) ≤ R*side n ∧
      δ*‖z.2.2.2.1-z.2.2.1.1‖ ≤ |inner ℝ (normal hk V) (z.2.2.2.1-z.2.2.1.1)|}

private theorem pc_meas_hyper (P : Chart k m) (V : Ortho k) (n : ℕ) :
    Measurable (fun x : pc_X k m => hyperMass P V n (x.1,x.2.1)) ∧
      Measurable (fun x : pc_X k m => hyperMass P V n (x.1,x.2.2)) := by
  have hl : Measurable (fun x : Sample k m => (V, x)) := measurable_prodMk_left
  -- named first, since unification against the goal would unfold the mass
  have h' := (measurable_hyperMass_joint P n).comp hl
  have h : Measurable (fun x : Sample k m => hyperMass P V n x) := h'
  have h1 : Measurable (fun x : pc_X k m => ((x.1, x.2.1) : Sample k m)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h2 : Measurable (fun x : pc_X k m => ((x.1, x.2.2) : Sample k m)) :=
    measurable_fst.prodMk measurable_snd.snd
  have e1 := h.comp h1
  have e2 := h.comp h2
  exact ⟨e1, e2⟩

private theorem pc_meas_disp : Measurable (fun x : pc_X k m => x.2.2.1 - x.2.1.1) := by
  have h1 : Measurable (fun x : pc_X k m => x.2.2.1) := measurable_snd.snd.fst
  have h2 : Measurable (fun x : pc_X k m => x.2.1.1) := measurable_snd.fst.fst
  exact h1.sub h2

private theorem pc_meas_trans (hk : 1 ≤ k) (V : Ortho k) (δ : ℝ) :
    MeasurableSet {x : pc_X k m |
      δ*‖x.2.2.1-x.2.1.1‖ ≤ |inner ℝ (normal hk V) (x.2.2.1-x.2.1.1)|} := by
  have h : MeasurableSet {y : E k | δ*‖y‖ ≤ |inner ℝ (normal hk V) y|} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact pc_meas_disp h

private theorem pc_meas_Q (P : Chart k m) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ) (a δ c : ℝ) (i : ℕ) :
    MeasurableSet (pc_Q P hk V n a δ c i) := by
  obtain ⟨hh1, hh2⟩ := pc_meas_hyper P V n
  have hp1 : Measurable (fun x : pc_X k m => PA x.1 x.2.1) :=
    continuous_PA.measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have hp2 : Measurable (fun x : pc_X k m => PA x.1 x.2.2) :=
    continuous_PA.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  have hd : Measurable (fun x : pc_X k m => dist x.2.1 x.2.2) :=
    measurable_snd.fst.dist measurable_snd.snd
  have m1 : MeasurableSet {x : pc_X k m | ‖PA x.1 x.2.2 - PA x.1 x.2.1‖ ≤ c*side n} :=
    measurableSet_le (hp2.sub hp1).norm measurable_const
  have m2 : MeasurableSet {x : pc_X k m | side n*2^i ≤ ‖x.2.2.1-x.2.1.1‖} :=
    measurableSet_le measurable_const pc_meas_disp.norm
  have m3 : MeasurableSet {x : pc_X k m | dist x.2.1 x.2.2 ≤ c*(2^i*side n)} :=
    measurableSet_le hd measurable_const
  exact (measurableSet_le measurable_const hh1).inter ((measurableSet_le measurable_const hh2).inter
    (m1.inter (m2.inter (m3.inter (pc_meas_trans hk V δ)))))

private theorem pc_meas_E (P : Chart k m) (hb : b ≤ k) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ)
    (a δ R : ℝ) : MeasurableSet (pc_E P hb hk V n a δ R) := by
  obtain ⟨hh1, hh2⟩ := pc_meas_hyper P V n
  have hs : Measurable (Prod.snd : Ortho k × pc_X k m → pc_X k m) := measurable_snd
  have hUA : Measurable (fun z : Ortho k × pc_X k m => (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h1 : Measurable (fun z : Ortho k × pc_X k m => ((z.1, z.2.1), z.2.2.1)) :=
    hUA.prodMk measurable_snd.snd.fst
  have h2 : Measurable (fun z : Ortho k × pc_X k m => ((z.1, z.2.1), z.2.2.2)) :=
    hUA.prodMk measurable_snd.snd.snd
  have q1 := (measurable_proj_joint (m := m) hb).comp h1
  have q2 := (measurable_proj_joint (m := m) hb).comp h2
  have hq1 : Measurable (fun z : Ortho k × pc_X k m => proj hb z.2.1 z.1 z.2.2.1) := q1
  have hq2 : Measurable (fun z : Ortho k × pc_X k m => proj hb z.2.1 z.1 z.2.2.2) := q2
  have g1 := hh1.comp hs
  have g2 := hh2.comp hs
  have n1 : MeasurableSet {z : Ortho k × pc_X k m |
      ENNReal.ofReal a ≤ hyperMass P V n (z.2.1,z.2.2.1)} :=
    measurableSet_le measurable_const g1
  have n2 : MeasurableSet {z : Ortho k × pc_X k m |
      ENNReal.ofReal a ≤ hyperMass P V n (z.2.1,z.2.2.2)} :=
    measurableSet_le measurable_const g2
  have n3 : MeasurableSet {z : Ortho k × pc_X k m |
      dist (proj hb z.2.1 z.1 z.2.2.1) (proj hb z.2.1 z.1 z.2.2.2) ≤ R*side n} :=
    measurableSet_le (hq1.dist hq2) measurable_const
  have n4 : MeasurableSet {z : Ortho k × pc_X k m |
      δ*‖z.2.2.2.1-z.2.2.1.1‖ ≤ |inner ℝ (normal hk V) (z.2.2.2.1-z.2.2.1.1)|} :=
    hs (pc_meas_trans hk V δ)
  exact n1.inter (n2.inter (n3.inter n4))

/-- The near pairs, and the shells on which the hyperplane estimate applies. -/
private def pc_S (P : Chart k m) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ) (a δ c d B : ℝ) :
    ℕ → Set (pc_X k m)
  | 0 => {x | dist x.2.1 x.2.2 ≤ d}
  | i+1 => {x | 4*Real.sqrt k ≤ δ*2^i ∧ x.1 ∈ matBox k m B ∧ x ∈ pc_Q P hk V n a δ c i}

private theorem pc_meas_S (P : Chart k m) (hk : 1 ≤ k) (V : Ortho k) (n : ℕ) (a δ c d B : ℝ)
    (i : ℕ) : MeasurableSet (pc_S P hk V n a δ c d B i) := by
  cases i with
  | zero =>
    have hd : Measurable (fun x : pc_X k m => dist x.2.1 x.2.2) :=
      measurable_snd.fst.dist measurable_snd.snd
    exact measurableSet_le hd measurable_const
  | succ i =>
    exact (MeasurableSet.const _).inter
      ((measurable_fst (measurableSet_matBox k m B)).inter (pc_meas_Q P hk V n a δ c i))

/-- Every pair of the event lies in the near part or in one of the shells. -/
private theorem pc_cover {hb : b ≤ k} {hk : 1 ≤ k} {V U : Ortho k} {n N : ℕ} {a δ R C₀ : ℝ}
    (hC₀ : 0 < C₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : pc_X k m} (hxb : x.1 ∈ matBox k m B)
    (hx : dist x.2.2 x.2.1 ≤ 2^N) (hU : (U,x) ∈ pc_E P hb hk V n a δ R)
    (g1 : ‖PA x.1 x.2.2 - PA x.1 x.2.1‖ ≤ C₀*side n)
    (g3 : dist x.2.1 x.2.2 ≤ C₀*(side n + ‖x.2.2.1-x.2.1.1‖)) :
    ∃ i ∈ Finset.range (n+N+1),
      x ∈ pc_S P hk V n a δ (3*C₀) (C₀*(2 + 8*Real.sqrt k)*(side n/δ)) B i := by
  obtain ⟨hU1, hU2, -, hU4⟩ := hU
  have hr := side_pos n
  have hh : ‖x.2.2.1-x.2.1.1‖ ≤ 2^N := by
    rw [← dist_eq_norm]
    refine le_trans ?_ hx
    rw [Prod.dist_eq]
    exact le_max_left _ _
  obtain ⟨i, hi, hle, hlow⟩ := shell_index (norm_nonneg _) hh n
  have hrδ : side n ≤ side n/δ := le_div_self hr.le hδ hδ1
  have hrδ0 : 0 ≤ side n/δ := hr.le.trans hrδ
  have hsq : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hnear : ‖x.2.2.1-x.2.1.1‖ ≤ (1+8*Real.sqrt k)*(side n/δ) →
      ∃ i ∈ Finset.range (n+N+1),
        x ∈ pc_S P hk V n a δ (3*C₀) (C₀*(2 + 8*Real.sqrt k)*(side n/δ)) B i := by
    intro h
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    change dist x.2.1 x.2.2 ≤ C₀*(2 + 8*Real.sqrt k)*(side n/δ)
    calc
      _ ≤ C₀*(side n/δ + (1+8*Real.sqrt k)*(side n/δ)) :=
        g3.trans (mul_le_mul_of_nonneg_left (add_le_add hrδ h) hC₀.le)
      _ = _ := by ring
  cases i with
  | zero =>
    refine hnear ?_
    rw [pow_zero, mul_one] at hle
    have : 0 ≤ 8*Real.sqrt k*(side n/δ) := by positivity
    linarith
  | succ i =>
    have hlow' : side n*2^i < ‖x.2.2.1-x.2.1.1‖ := by
      rcases hlow with h | h
      · exact absurd h (Nat.succ_ne_zero i)
      · simpa using h
    rw [pow_succ] at hle
    by_cases hc : 4*Real.sqrt k ≤ δ*2^i
    · have hD : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      have h1 : side n ≤ 2^i*side n := le_mul_of_one_le_left hr.le hD
      have h0 : 0 ≤ C₀*side n := by positivity
      refine ⟨i+1, hi, hc, hxb, hU1, hU2, g1.trans (by linarith), hlow'.le, ?_, hU4⟩
      calc
        _ ≤ C₀*(2^i*side n + 2*(2^i*side n)) :=
          g3.trans (mul_le_mul_of_nonneg_left (add_le_add h1 (by linarith)) hC₀.le)
        _ = _ := by ring
    · refine hnear ?_
      have hc' := lt_of_not_ge hc
      have h1 : (2:ℝ)^i ≤ 4*Real.sqrt k/δ := by
        rw [le_div_iff₀ hδ]
        linarith
      calc
        _ ≤ side n*(4*Real.sqrt k/δ*2) :=
          hle.trans (mul_le_mul_of_nonneg_left (by linarith) hr.le)
        _ = 8*Real.sqrt k*(side n/δ) := by ring
        _ ≤ _ := by linarith

/-- Frame probabilities and masses of the shells. -/
private def pc_w (K C₀ : ℝ) (b : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => K*(C₀*((2:ℝ)^i)⁻¹)^b

private def pc_v (m n : ℕ) (s a δ C₁ v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | i+1 => C₁*((2:ℝ)^i)^(-(m:ℝ))*δ^(-(m:ℝ))*(side n^s/a)^2*(2^i*side n)^s

private theorem pc_w_nonneg {K C₀ : ℝ} (hK : 0 < K) (hC₀ : 0 < C₀) (b i : ℕ) :
    0 ≤ pc_w K C₀ b i := by
  cases i with
  | zero => exact zero_le_one
  | succ i => rw [pc_w]; positivity

private theorem pc_v_nonneg {a δ C₁ v₀ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁) (hv₀ : 0 ≤ v₀)
    (m n i : ℕ) : 0 ≤ pc_v m n s a δ C₁ v₀ i := by
  have hr := side_pos n
  cases i with
  | zero => exact hv₀
  | succ i => rw [pc_v]; positivity

private theorem pc_sum_le (hs : 0 < s) {K C₀ C₁ v₀ a δ : ℝ} (hK : 0 < K) (hC₀ : 0 < C₀)
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (m n b N : ℕ) :
    ∑ i ∈ Finset.range (n+N+1), pc_w K C₀ b i * pc_v m n s a δ C₁ v₀ i ≤
      v₀ + K*C₀^b*C₁*((2:ℝ)^N)^s*(N+1) *
        ((n+1)*(δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b)))) := by
  have hr := side_pos n
  rw [Finset.sum_range_succ']
  let X : ℝ := δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b))
  have hX : 0 ≤ X := by positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+N)) :
      pc_w K C₀ b (i+1) * pc_v m n s a δ C₁ v₀ (i+1) ≤ K*C₀^b*C₁*((2:ℝ)^N)^s*X := by
    have h := pc_shell_power hs m b n N i (Finset.mem_range.mp hi).le
    calc
      _ = (K*C₀^b*C₁*(δ^(-(m:ℝ))*(side n^s/a)^2)) *
          ((((2:ℝ)^i)⁻¹)^b * (((2:ℝ)^i)^(-(m:ℝ)) * (2^i*side n)^s)) := by
        rw [pc_w, pc_v, mul_pow]
        ring
      _ ≤ (K*C₀^b*C₁*(δ^(-(m:ℝ))*(side n^s/a)^2)) *
          (((2:ℝ)^N)^s * side n^(min s ((m:ℝ)+b))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by simp only [X]; ring
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : ((n+N : ℕ) : ℝ) ≤ (N+1)*(n+1) := by
    push_cast
    have : (0:ℝ) ≤ (N:ℝ)*n := by positivity
    linarith
  have h3 : ((n+N : ℕ) : ℝ) * (K*C₀^b*C₁*((2:ℝ)^N)^s*X) ≤
      ((N+1)*(n+1) : ℝ) * (K*C₀^b*C₁*((2:ℝ)^N)^s*X) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : pc_w K C₀ b 0 * pc_v m n s a δ C₁ v₀ 0 = v₀ := by
    rw [pc_w, pc_v, one_mul]
  rw [h4, add_comm]
  refine add_le_add le_rfl ((h1.trans h3).trans_eq ?_)
  simp only [X]
  ring

/-- The estimate with one transverse column, summed over all displacement shells. -/
theorem pairCost_le (hk : 1 ≤ k) (hb : 1 ≤ b) (hbk : b < k) (hs : 0 < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B) (hz : ∀ A ∉ matBox k m B, P.σ A = 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a δ : ℝ), 0 < a → 0 < δ → δ ≤ 1 →
      pairCost P hbk.le hk a δ R n ≤ ENNReal.ofReal
        (C*(side n/δ)^s + C*(n+1)*δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b))) := by
  obtain ⟨C₀, hC₀, hgeo⟩ := pair_geometry k m b hbk.le B R hB hR
  obtain ⟨K, hK, hcap⟩ := sphere_cap k b hb hbk.le
  obtain ⟨C₁, hC₁, hshell⟩ := shell_cost hk hs hB hM hv hξ hz (3*C₀) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ P.K, ∀ y ∈ P.K, dist x y ≤ 2^N := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hv.compact.isBounded
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
    exact ⟨N, fun x hx y hy => (hD hx hy).trans hN.le⟩
  have hsq : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hC₄ : 0 < C₀*(2 + 8*Real.sqrt k) := by positivity
  have hT : 0 ≤ (P.ξ univ).toReal := ENNReal.toReal_nonneg
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = M*(C₀*(2 + 8*Real.sqrt k))^s*M*(P.ξ univ).toReal := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = K*C₀^b*C₁*((2:ℝ)^N)^s*(N+1) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  refine ⟨A₁+A₂+1, by positivity, ?_⟩
  intro n a δ ha hδ hδ1
  have hr := side_pos n
  have hd : 0 < C₀*(2 + 8*Real.sqrt k)*(side n/δ) := by positivity
  have hv₀ : 0 ≤ A₁*(side n/δ)^s := by positivity
  suffices hV : ∀ V : Ortho k, ∫⁻ U, ∫⁻ A, ((P.σ A).prod (P.σ A))
      {p | ENNReal.ofReal a ≤ hyperMass P V n (A,p.1) ∧
        ENNReal.ofReal a ≤ hyperMass P V n (A,p.2) ∧
        dist (proj hbk.le A U p.1) (proj hbk.le A U p.2) ≤ R*side n ∧
        δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ∂P.ξ ∂frameLaw k ≤
      ENNReal.ofReal ((A₁+A₂+1)*(side n/δ)^s +
        (A₁+A₂+1)*(n+1)*δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b))) by
    refine (lintegral_mono (g := fun _ => _) hV).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  intro V
  have hE := pc_meas_E P hbk.le hk V n a δ R
  have hsum := shell_sum (frameLaw k) (pc_pairs P) (pc_E P hbk.le hk V n a δ R) (n+N+1)
    (pc_S P hk V n a δ (3*C₀) (C₀*(2 + 8*Real.sqrt k)*(side n/δ)) B) (pc_w K C₀ b)
    (pc_v m n s a δ C₁ (A₁*(side n/δ)^s)) hE
    (fun i _ => pc_meas_S P hk V n a δ _ _ B i)
    (fun i _ => pc_w_nonneg hK hC₀ b i) (fun i _ => pc_v_nonneg hδ hC₁ hv₀ m n i) ?_ ?_ ?_
  · have hsl (U : Ortho k) : pc_pairs P {x | (U,x) ∈ pc_E P hbk.le hk V n a δ R} =
        ∫⁻ A, ((P.σ A).prod (P.σ A))
          {p | ENNReal.ofReal a ≤ hyperMass P V n (A,p.1) ∧
            ENNReal.ofReal a ≤ hyperMass P V n (A,p.2) ∧
            dist (proj hbk.le A U p.1) (proj hbk.le A U p.2) ≤ R*side n ∧
            δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ∂P.ξ :=
      pc_pairs_apply P (measurable_prodMk_left hE)
    simp_rw [hsl] at hsum
    refine hsum.trans (ENNReal.ofReal_le_ofReal
      ((pc_sum_le hs hK hC₀ hC₁ hδ m n b N).trans ?_))
    rw [← hA₂]
    have hX : 0 ≤ (n+1)*(δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b))) := by positivity
    have h3 : 0 ≤ (side n/δ)^s := by positivity
    calc
      _ ≤ (A₁+A₂+1)*(side n/δ)^s + (A₁+A₂+1)*
          ((n+1)*(δ^(-(m:ℝ))*(side n^s/a)^2*side n^(min s ((m:ℝ)+b)))) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) h3)
          (mul_le_mul_of_nonneg_right (by linarith) hX)
      _ = _ := by ring
  · intro i _
    cases i with
    | zero =>
      refine (pc_near hs hM hv hd).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [pc_v, hA₁, Real.mul_rpow hC₄.le (by positivity)]
      ring
    | succ i =>
      by_cases h : 4*Real.sqrt k ≤ δ*2^i
      · have hsub : pc_S P hk V n a δ (3*C₀) (C₀*(2 + 8*Real.sqrt k)*(side n/δ)) B (i+1) ⊆
            pc_Q P hk V n a δ (3*C₀) i := fun x hx => hx.2.2
        refine (measure_mono hsub).trans ?_
        rw [pc_pairs_apply P (pc_meas_Q P hk V n a δ (3*C₀) i)]
        exact hshell V n i a δ ha hδ hδ1 h
      · have hsub : pc_S P hk V n a δ (3*C₀) (C₀*(2 + 8*Real.sqrt k)*(side n/δ)) B (i+1) ⊆ ∅ :=
          fun x hx => absurd hx.1 h
        refine (measure_mono hsub).trans ?_
        rw [measure_empty]
        exact zero_le
  · intro i _ x hx
    cases i with
    | zero =>
      rw [pc_w, ENNReal.ofReal_one]
      exact prob_le_one
    | succ i =>
      obtain ⟨-, hxb, -, -, -, hxh, -, -⟩ := hx
      have hi0 : (0:ℝ) < 2^i := by positivity
      have hpos : 0 < ‖x.2.2.1-x.2.1.1‖ := lt_of_lt_of_le (by positivity) hxh
      refine (measure_mono ?_).trans ((hcap (x.2.2.1-x.2.1.1) (C₀*side n)
        (norm_pos_iff.mp hpos) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro U hU
        exact (hgeo x.1 hxb U x.2.1 x.2.2 n hU.2.2.1).2.1
      · rw [pc_w]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ b) hK.le
        rw [div_le_iff₀ hpos]
        calc
          C₀*side n = C₀*((2:ℝ)^i)⁻¹*(side n*2^i) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hxh (by positivity)
  · filter_upwards [pc_pairs_ae hv] with x hx U hU
    obtain ⟨hxb, hx1, hx2⟩ := hx
    obtain ⟨g1, -, g3⟩ := hgeo x.1 hxb U x.2.1 x.2.2 n hU.2.2.1
    exact pc_cover hC₀ hδ hδ1 hxb (hN _ hx2 _ hx1) hU g1 g3

end NullSections
