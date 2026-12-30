-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.OrdinaryBands

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan
variable {k m q j : ℕ} {s z B D M C : ℝ} {R : ClassOf k m}
attribute [local instance] matrixLaw_isFinite

def lineBudget (k m q l : ℕ) (s M D R K : ℝ) :=
  1 + M*M + (R + Real.sqrt (m+q : ℕ) * (k * D * R)) +
    projectedFactor s (m+(q:ℝ)) l ^ 2 * (gainFactor (m+q) l * K)^2

theorem slow_lineBudget (k m q l : ℕ) (s M D : ℝ) {J : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop) {R K : ℕ → ℝ} (hR : Slow J R) (hK : Slow J K) :
    Slow J (fun i ↦ lineBudget k m q l s M D (R i) (K i)) := by
  unfold lineBudget
  exact Slow.add hJ (Slow.add hJ (Slow.const hJ _) (Slow.add hJ hR
    ((Slow.const hJ _).mul ((Slow.const hJ _).mul hR))))
    ((Slow.const hJ _).mul (((Slow.const hJ _).mul hK).pow 2))

def GraphFirstMoment (k m q j : ℕ) (s B M D κ : ℝ) (l : ℕ) : Prop :=
  ∃ C : ℝ, ∃ b : ℕ, 0 < C ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q) (R K H : ℝ) (J n : ℕ),
    a.law ≤ boxLaw k m q D → Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R →
    Q.mass ≤ ENNReal.ofReal (M*M) → 1 ≤ R → 1 ≤ H → 1 ≤ n →
    Profile Q q D s K J →
    (∫⁻ w, ENNReal.ofReal (bandSize (output Q H (fullEnv Q q l) w.1) n) ∂samples Q a) ≤
      ENNReal.ofReal (C * lineBudget k m q l s M D R K ^ b * (H * side n ^ κ))

theorem graph_construction (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hB : 0 < B)
    (hc : Common R j s B M) (hξ : ∀ n P, R n P → P.ξ = matrixLaw k m B)
    (p : DeepParams m q s z 0) (l : ℕ) (hl : (z-(m+(q:ℝ)))/2 < l)
    (hsupp : ∀ r : DeepChain R z, ∃ L : ℕ → ℝ, Slow r.level L ∧
      ∀ᶠ i in atTop, 1 ≤ L i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (L i))
    (hline : GraphFirstMoment k m q j s B M (B+q) p.kappa l) : BandConstruction R M p := by
  intro r
  let D := B + (q:ℝ)
  let U := (matrixLaw q m 1 univ).toReal
  have hD : 1 ≤ D := by unfold D; linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  have hd := zero_lt_one.trans_le hD
  have hu : 0 ≤ U := ENNReal.toReal_nonneg
  have hM := hc.pos
  have hs := p.dim_lt_s
  have hn := r.tendsto_level
  obtain ⟨L,hL,hL'⟩ := hsupp r
  obtain ⟨E,hE,hprof⟩ := profile_bound hk (show 1 ≤ m+q by omega) hd
  obtain ⟨A,hA,hbound⟩ := center_norm_bound k m q D hs (ENNReal.ofReal U)
    ENNReal.ofReal_ne_top hM.le
  obtain ⟨C,b,hC,hfine⟩ := hline
  let N := M*M+1
  let K (i : ℕ) := E * L i ^ (k+m) * N
  let J (i : ℕ) := p.L * r.level i
  let loss (i : ℕ) := A * (Real.sqrt (M*U) * (CapIncrement.majorNormConst (m+q) l * K i *
      dyadicPowerConst ((s-(m+(q:ℝ)))/2)))
  let top (i : ℕ) := C * lineBudget k m q l s M D (L i) (K i) ^ b
  let V (i : ℕ) := |gainFactor (m+q) l * K i| + |middleFactor q m M| + |loss i| + |top i|
  have hK : Slow r.level K :=
    ((Slow.const hn _).mul (hL.pow _)).mul (Slow.const hn _)
  have hLoss : Slow r.level loss := (Slow.const hn _).mul ((Slow.const hn _).mul
    (((Slow.const hn _).mul hK).mul (Slow.const hn _)))
  have hTop : Slow r.level top :=
    (Slow.const hn _).mul ((slow_lineBudget k m q l s M D hn hL hK).pow b)
  have hV : Slow r.level V := Slow.add hn (Slow.add hn
    (Slow.add hn ((Slow.const hn _).mul hK).abs (Slow.const hn _)) hLoss.abs) hTop.abs
  have hle (i : ℕ) : gainFactor (m+q) l * K i ≤ |V i| ∧ middleFactor q m M ≤ |V i| ∧
      loss i ≤ |V i| ∧ top i ≤ |V i| := by
    have h := le_abs_self (V i)
    unfold V at h
    have h₁ := le_abs_self (gainFactor (m+q) l * K i)
    have h₂ := le_abs_self (middleFactor q m M)
    have h₃ := le_abs_self (loss i)
    have h₄ := le_abs_self (top i)
    have z₁ := abs_nonneg (gainFactor (m+q) l * K i)
    have z₂ := abs_nonneg (middleFactor q m M)
    have z₃ := abs_nonneg (loss i)
    have z₄ := abs_nonneg (top i)
    unfold V
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hN : 1 ≤ N := le_add_of_nonneg_left (mul_self_nonneg _)
  have hp : ∀ᶠ i in atTop, Profile (r.Q i) q D s (K i) (J i) := by
    filter_upwards [hL'] with i hi
    have hμ := r.mass_le hc i
    rw [Chart.mass_eq] at hμ
    have hsub : M*M ≤ N := le_add_of_nonneg_right zero_le_one
    refine hprof _ N (L i) s (J i) hN hi.1 (hμ.trans (ENNReal.ofReal_le_ofReal hsub)) ?_ ?_
    · intro t ht ht1 x
      exact (r.avg_growth hc i t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hsub (by positivity)))
    · exact nonpos_iff_eq_zero.mp ((measure_mono (compl_subset_compl.mpr hi.2)).trans
        (r.valid hc i).avg_on_K.le)
  refine ⟨l,V,fun i ↦ recordSquare (r.Q i) q s (K i) l (J i),hl,hV,?_,?_⟩
  · filter_upwards [hp] with i hi n _
    rw [recordSquare_root _ _ _ hi.1]
    exact mul_le_mul_of_nonneg_right (hle i).1 (tsum_nonneg (capTerm_nonneg _ _ _ _ _ _))
  filter_upwards [hp,hL',hn.eventually (eventually_ge_atTop 1)] with i hi hli hlev
  let Q := r.Q i
  let a := ordinary Q.ξ q
  have hv := r.valid hc i
  have hdQ : Q.ξ = matrixLaw k m B := hξ (r.n i) (r.P i) (r.admissible i)
  have hbox : a.law ≤ boxLaw k m q D := ordinary_le hdQ
  have ha : a.CenterBound D (ENNReal.ofReal U) := by
    unfold U
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ordinary_center_le hdQ hB hq
  have hlaw := (r.cut_common hc).law i _ rfl
  obtain ⟨hg,hg'⟩ := hbound Q a B j ha hv hlaw
  obtain ⟨_,hmiddle,hloss,htop⟩ := hle i
  have hmass := r.mass_le hc i
  have hfr := center_fourier_ae hk (show 1 ≤ m+q by omega) hd hv hM.le hs
  have hpG : 1 ≤ p.G * r.level i := Nat.mul_pos (by linarith [p.two_lt_G]) hlev
  refine hi.ordinary_model p rfl hpG hfr hbox hD hv hM.le hlaw hmass hu ha hg hg' l
    |V i| hmiddle hloss ?_
  intro n hpos
  have ht := side_pos n
  have ht' := side_pos (r.level i)
  refine (hfine Q a (L i) (K i) _ (J i) n hbox hv hli.2 hmass hli.1
    (one_le_deep_height m (r.level i)) hpos hi).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htop (by positivity))

end FlagShear.Plan

end NullSections
