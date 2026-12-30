-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Borel
public import NullSections.TailGain
public import NullSections.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b : ℕ} {U H R : ℝ} {P : Chart k m}

private lemma sfinite_matrixVolume (l m : ℕ) : SFinite (matrixVolume l m) := by
  unfold matrixVolume
  infer_instance

private lemma measurable_hyperMass (P : Chart k m) (n : ℕ) :
    Measurable (fun ω : Draw k m => hyperMass P ω.2 n ω.1) := by
  haveI : SFinite (matrixVolume 1 m) := sfinite_matrixVolume 1 m
  have hp1 : Measurable (fun p : Draw k m × Mat 1 m => p.1) := measurable_fst
  have hp11 : Measurable (fun p : Draw k m × Mat 1 m => p.1.1) := by
    have h := (show Measurable (Prod.fst : Draw k m → Sample k m) from measurable_fst).comp hp1
    exact h
  have hp111 : Measurable (fun p : Draw k m × Mat 1 m => p.1.1.1) := by
    have h := (show Measurable (Prod.fst : Sample k m → Mat k m) from measurable_fst).comp hp11
    exact h
  have hp112 : Measurable (fun p : Draw k m × Mat 1 m => p.1.1.2) := by
    have h := (show Measurable (Prod.snd : Sample k m → Z k m) from measurable_snd).comp hp11
    exact h
  have hp12 : Measurable (fun p : Draw k m × Mat 1 m => p.1.2) := by
    have h := (show Measurable (Prod.snd : Draw k m → Ortho k) from measurable_snd).comp hp1
    exact h
  have hp2 : Measurable (fun p : Draw k m × Mat 1 m => p.2) := measurable_snd
  have hmap : Measurable (fun p : Draw k m × Mat 1 m => ((p.1.2, p.1.1.1), p.2)) :=
    (hp12.prodMk hp111).prodMk hp2
  have hrep : Measurable (fun p : Draw k m × Mat 1 m => replaceColumns p.1.1.1 p.1.2 p.2) := by
    have hcomp := (measurable_replaceColumns_joint (k := k) (m := m) (l := 1)).comp hmap
    exact hcomp
  have hcell : Measurable (fun p : Draw k m × Mat 1 m => spatialCell n p.1.1.2) := by
    have hcomp := (measurable_spatialCell (k := k) (m := m) n).comp hp112
    exact hcomp
  have hjoint : Measurable (fun p : Draw k m × Mat 1 m =>
      P.σ (replaceColumns p.1.1.1 p.1.2 p.2) (spatialCube n (spatialCell n p.1.1.2))) := by
    intro s hs
    have heq : (fun p : Draw k m × Mat 1 m =>
        P.σ (replaceColumns p.1.1.1 p.1.2 p.2) (spatialCube n (spatialCell n p.1.1.2))) ⁻¹' s =
        ⋃ q : (Fin k → ℤ) × (Fin m → ℤ),
          ((fun p' : Draw k m × Mat 1 m => spatialCell n p'.1.1.2) ⁻¹' {q} ∩
            (fun p' : Draw k m × Mat 1 m =>
              P.σ (replaceColumns p'.1.1.1 p'.1.2 p'.2) (spatialCube n q)) ⁻¹' s) := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      constructor
      · intro hp
        exact ⟨spatialCell n p.1.1.2, rfl, hp⟩
      · rintro ⟨q, hq, hp⟩
        rw [hq]
        exact hp
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    have hq_meas : MeasurableSet
        ((fun p' : Draw k m × Mat 1 m => spatialCell n p'.1.1.2) ⁻¹' {q}) :=
      hcell (MeasurableSet.singleton q)
    have hσ_meas : Measurable (fun p' : Draw k m × Mat 1 m =>
        P.σ (replaceColumns p'.1.1.1 p'.1.2 p'.2) (spatialCube n q)) := by
      have h1 : Measurable (fun p' : Draw k m × Mat 1 m =>
          P.σ (replaceColumns p'.1.1.1 p'.1.2 p'.2)) := by
        have h := P.σ.measurable.comp hrep
        exact h
      have h2 : Measurable (fun μ : Measure (Z k m) => μ (spatialCube n q)) :=
        Measure.measurable_coe (measurableSet_spatialCube n q)
      have h3 := h2.comp h1
      exact h3
    exact hq_meas.inter (hσ_meas hs)
  exact hjoint.lintegral_prod_right'

private lemma measurable_tubeMass (P : Chart k m) (hb : b ≤ k) (R : ℝ) (n : ℕ) :
    Measurable (fun ω : Draw k m =>
      P.σ ω.1.1 {y | dist (proj hb ω.1.1 ω.2 y) (proj hb ω.1.1 ω.2 ω.1.2) ≤ R * side n}) := by
  let B : Set (Draw k m × Z k m) :=
    {z | dist (proj hb z.1.1.1 z.1.2 z.2) (proj hb z.1.1.1 z.1.2 z.1.1.2) ≤ R * side n}
  have hz1 : Measurable (fun z : Draw k m × Z k m => z.1) := measurable_fst
  have hz11 : Measurable (fun z : Draw k m × Z k m => z.1.1) := by
    have h := (show Measurable (Prod.fst : Draw k m → Sample k m) from measurable_fst).comp hz1
    exact h
  have hz111 : Measurable (fun z : Draw k m × Z k m => z.1.1.1) := by
    have h := (show Measurable (Prod.fst : Sample k m → Mat k m) from measurable_fst).comp hz11
    exact h
  have hz112 : Measurable (fun z : Draw k m × Z k m => z.1.1.2) := by
    have h := (show Measurable (Prod.snd : Sample k m → Z k m) from measurable_snd).comp hz11
    exact h
  have hz12 : Measurable (fun z : Draw k m × Z k m => z.1.2) := by
    have h := (show Measurable (Prod.snd : Draw k m → Ortho k) from measurable_snd).comp hz1
    exact h
  have hz2 : Measurable (fun z : Draw k m × Z k m => z.2) := measurable_snd
  have hmap1 : Measurable (fun z : Draw k m × Z k m => ((z.1.2, z.1.1.1), z.2)) :=
    (hz12.prodMk hz111).prodMk hz2
  have hmap2 : Measurable (fun z : Draw k m × Z k m => ((z.1.2, z.1.1.1), z.1.1.2)) :=
    (hz12.prodMk hz111).prodMk hz112
  have hg1 : Measurable (fun z : Draw k m × Z k m => proj hb z.1.1.1 z.1.2 z.2) := by
    have hcomp := (measurable_proj_joint (m := m) hb).comp hmap1
    exact hcomp
  have hg2 : Measurable (fun z : Draw k m × Z k m => proj hb z.1.1.1 z.1.2 z.1.1.2) := by
    have hcomp := (measurable_proj_joint (m := m) hb).comp hmap2
    exact hcomp
  have hB : MeasurableSet B := (hg1.dist hg2) measurableSet_Iic
  have hκ_meas : Measurable (fun ω : Draw k m => P.σ ω.1.1) := by
    have h1 : Measurable (fun ω : Draw k m => ω.1) := measurable_fst
    have h11 : Measurable (fun ω : Draw k m => ω.1.1) := by
      have h := (show Measurable (Prod.fst : Sample k m → Mat k m) from measurable_fst).comp h1
      exact h
    have h := P.σ.measurable.comp h11
    exact h
  let κ : ProbabilityTheory.Kernel (Draw k m) (Z k m) := ⟨fun ω => P.σ ω.1.1, hκ_meas⟩
  haveI : ProbabilityTheory.IsFiniteKernel κ := by
    obtain ⟨C, hC, hσ⟩ := P.finiteKernel.exists_univ_le
    exact ⟨C, hC, fun ω => hσ ω.1.1⟩
  have heq : (fun ω : Draw k m =>
        P.σ ω.1.1 {y | dist (proj hb ω.1.1 ω.2 y) (proj hb ω.1.1 ω.2 ω.1.2) ≤ R * side n}) =
      fun ω => ∫⁻ y, B.indicator (1 : Draw k m × Z k m → ℝ≥0∞) (ω, y) ∂(κ ω) := by
    funext ω
    change κ ω (Prod.mk ω ⁻¹' B) = _
    rw [← lintegral_indicator_one (measurable_prodMk_left hB)]
    congr 1
  rw [heq]
  exact (measurable_const.indicator hB).lintegral_kernel_prod_right'

private lemma measurable_frameSection {A : Set (Draw k m)} (hA : MeasurableSet A) :
    Measurable (fun x : Sample k m => frameLaw k (Prod.mk x ⁻¹' A)) := by
  have heq : (fun x : Sample k m => frameLaw k (Prod.mk x ⁻¹' A)) =
      fun x => ∫⁻ V : Ortho k, A.indicator (1 : Draw k m → ℝ≥0∞) (x, V) ∂frameLaw k := by
    funext x
    rw [← lintegral_indicator_one (measurable_prodMk_left hA)]
    congr 1
  rw [heq]
  exact (measurable_const.indicator hA).lintegral_prod_right'

/-- Choosing the two tests in the proof of Proposition 2.1. At arbitrarily small sides, the
samples with the next two properties have mass at least side n ^ η. The conditional cell mass is
large with probability at least side n ^ η in the frame. The tube mass is large with probability
at least 1/2 in the frame. -/
theorem good_scales (hb : b ≤ k) (hmass : 0 < P.mass) (rec : Recurrent P U)
    (tube : ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂draws P, ∀ᶠ n in atTop, ENNReal.ofReal (side n ^ (H+η)) ≤
      P.σ ω.1.1 {x | dist (proj hb ω.1.1 ω.2 x) (proj hb ω.1.1 ω.2 ω.1.2) ≤ R*side n})
    (η : ℝ) (hη : 0 < η) :
    ∃ᶠ n in atTop, ENNReal.ofReal (side n ^ η) ≤ P.joint {x |
      ENNReal.ofReal (side n ^ η) ≤
        frameLaw k {V | ENNReal.ofReal (side n ^ (U+η)) ≤ hyperMass P V n x} ∧
      1/2 ≤ frameLaw k {V | ENNReal.ofReal (side n ^ (H+η)) ≤
        P.σ x.1 {y | dist (proj hb x.1 V y) (proj hb x.1 V x.2) ≤ R*side n}}} := by
  let T : ℕ → Set (Draw k m) := fun n =>
    {ω | ENNReal.ofReal (side n ^ (H + η)) ≤
      P.σ ω.1.1 {y | dist (proj hb ω.1.1 ω.2 y) (proj hb ω.1.1 ω.2 ω.1.2) ≤ R * side n}}
  have hT_meas : ∀ n, MeasurableSet (T n) := fun n =>
    (measurable_tubeMass P hb R n) measurableSet_Ici
  let Ttail : ℕ → Set (Draw k m) := fun N => ⋂ n ≥ N, T n
  have hTtail_meas : ∀ N, MeasurableSet (Ttail N) := fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hT_meas n
  let S : ℕ → Set (Sample k m) := fun N =>
    {x | (1 / 2 : ℝ≥0∞) ≤ frameLaw k (Prod.mk x ⁻¹' Ttail N)}
  have hS_meas : ∀ N, MeasurableSet (S N) := fun N =>
    (measurable_frameSection (hTtail_meas N)) measurableSet_Ici
  have hhalf_lt_one : (1 / 2 : ℝ≥0∞) < 1 := by
    by_contra h
    have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := not_lt.mp h
    have h2 := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) h1
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h2
    norm_num at h2
  have htube0 : ∀ᵐ ω ∂P.joint.prod (frameLaw k), ∀ᶠ n in atTop, ω ∈ T n := tube η hη
  have htube_ae : ∀ᵐ x ∂P.joint, ∀ᵐ V ∂frameLaw k, ∀ᶠ n in atTop, (x, V) ∈ T n :=
    Measure.ae_ae_of_ae_prod htube0
  have hS_ae : ∀ᵐ x ∂P.joint, x ∈ ⋃ N, S N := by
    refine htube_ae.mono fun x hx => ?_
    let A : ℕ → Set (Ortho k) := fun N => Prod.mk x ⁻¹' Ttail N
    have hA_mono : Monotone A := by
      intro N₁ N₂ hN V hV
      simp only [A, Ttail, mem_preimage, mem_iInter] at hV ⊢
      exact fun n hn => hV n (hN.trans hn)
    have hA_meas : ∀ N, MeasurableSet (A N) := fun N =>
      measurable_prodMk_left (hTtail_meas N)
    have hA_union : ∀ᵐ V ∂frameLaw k, V ∈ ⋃ N, A N := by
      refine hx.mono fun V hV => ?_
      rw [Filter.eventually_atTop] at hV
      rcases hV with ⟨N, hN⟩
      exact mem_iUnion.mpr ⟨N, by simpa [A, Ttail] using hN⟩
    have hcompl : frameLaw k (⋃ N, A N)ᶜ = 0 := ae_iff.mp hA_union
    have h1 : (1 : ℝ≥0∞) ≤ frameLaw k (⋃ N, A N) := by
      have hle : frameLaw k univ ≤ frameLaw k (⋃ N, A N) + frameLaw k (⋃ N, A N)ᶜ := by
        rw [← union_compl_self (⋃ N, A N)]
        exact measure_union_le _ _
      rw [hcompl, add_zero, measure_univ] at hle
      exact hle
    have hsup : frameLaw k (⋃ N, A N) = ⨆ N, frameLaw k (A N) := by
      classical
      let f : ℕ → Ortho k → ℝ≥0∞ := fun N => (A N).indicator (1 : Ortho k → ℝ≥0∞)
      have hf_meas : ∀ N, Measurable (f N) := fun N =>
        measurable_const.indicator (hA_meas N)
      have hf_mono : Monotone f := by
        intro N₁ N₂ hN V
        dsimp only [f]
        by_cases hV : V ∈ A N₁
        · rw [Set.indicator_apply, if_pos hV, Set.indicator_apply, if_pos (hA_mono hN hV)]
        · rw [Set.indicator_apply, if_neg hV]
          exact zero_le
      have hpoint : (⋃ N, A N).indicator (1 : Ortho k → ℝ≥0∞) = fun V => ⨆ N, f N V := by
        funext V
        by_cases hV : V ∈ ⋃ N, A N
        · rcases mem_iUnion.mp hV with ⟨N₀, hN₀⟩
          rw [Set.indicator_apply, if_pos hV, Pi.one_apply]
          refine le_antisymm ?_ (iSup_le fun N => ?_)
          · calc (1 : ℝ≥0∞) = f N₀ V := by
                  dsimp only [f]
                  rw [Set.indicator_apply, if_pos hN₀, Pi.one_apply]
              _ ≤ ⨆ N, f N V := le_iSup (fun N => f N V) N₀
          · dsimp only [f]
            by_cases hN : V ∈ A N
            · rw [Set.indicator_apply, if_pos hN, Pi.one_apply]
            · rw [Set.indicator_apply, if_neg hN]
              exact zero_le
        · rw [Set.indicator_apply, if_neg hV]
          symm
          refine le_antisymm (iSup_le fun N => ?_) zero_le
          have hN : V ∉ A N := fun h => hV (mem_iUnion.mpr ⟨N, h⟩)
          dsimp only [f]
          rw [Set.indicator_apply, if_neg hN]
      rw [← lintegral_indicator_one (MeasurableSet.iUnion hA_meas), hpoint]
      dsimp only
      rw [lintegral_iSup hf_meas hf_mono]
      congr 1
      funext N
      exact lintegral_indicator_one (hA_meas N)
    rw [hsup] at h1
    have hlt : (1 / 2 : ℝ≥0∞) < ⨆ N, frameLaw k (A N) := hhalf_lt_one.trans_le h1
    rcases lt_iSup_iff.mp hlt with ⟨N, hN⟩
    exact mem_iUnion.mpr ⟨N, hN.le⟩
  have hS_exists : ∃ N₀ : ℕ, 0 < P.joint (S N₀) := by
    have hcompl : P.joint (⋃ N, S N)ᶜ = 0 := ae_iff.mp hS_ae
    have hle : P.mass ≤ P.joint (⋃ N, S N) := by
      have h1 : P.joint univ ≤ P.joint (⋃ N, S N) + P.joint (⋃ N, S N)ᶜ := by
        rw [← union_compl_self (⋃ N, S N)]
        exact measure_union_le _ _
      rw [hcompl, add_zero] at h1
      exact h1
    by_contra h
    have hall : ∀ N, P.joint (S N) = 0 := fun N =>
      le_antisymm (not_lt.mp fun hpos => h ⟨N, hpos⟩) zero_le
    have hzero : P.joint (⋃ N, S N) = 0 := by
      refine le_antisymm ?_ zero_le
      calc P.joint (⋃ N, S N) ≤ ∑' N, P.joint (S N) := measure_iUnion_le S
        _ = 0 := by simp [hall]
    rw [hzero] at hle
    exact not_lt_of_ge hle hmass
  rcases hS_exists with ⟨N₀, hS0_pos⟩
  let S0 : Set (Sample k m) := S N₀
  have hS0_meas : MeasurableSet S0 := hS_meas N₀
  let E : ℕ → Set (Draw k m) := fun n =>
    {ω | ENNReal.ofReal (side n ^ (U + η)) ≤ hyperMass P ω.2 n ω.1}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (measurable_hyperMass P n) measurableSet_Ici
  let F : ℕ → Set (Draw k m) := fun n => E n ∩ (S0 ×ˢ (univ : Set (Ortho k)))
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n =>
    (hE_meas n).inter (hS0_meas.prod MeasurableSet.univ)
  have hF_freq : ∃ᶠ n in atTop, ENNReal.ofReal (side n ^ (η / 2)) ≤ draws P (F n) := by
    by_contra hnf
    rw [Filter.not_frequently] at hnf
    have htail : ∀ᶠ n in atTop, draws P (F n) ≤ ENNReal.ofReal (side n ^ (η / 2)) * 1 :=
      hnf.mono fun n hn => by rw [mul_one]; exact (not_le.mp hn).le
    have hav : ∀ᵐ ω ∂draws P, ∀ᶠ n in atTop, ω ∉ F n :=
      ae_avoid_power_tail (half_pos hη) ENNReal.one_ne_top htail
    have hrec : ∀ᵐ ω ∂draws P, ∃ᶠ n in atTop, ω ∈ E n := rec η hη
    have hnot : ∀ᵐ ω ∂draws P, ω ∉ S0 ×ˢ (univ : Set (Ortho k)) := by
      filter_upwards [hav, hrec] with ω h1 h2 hmem
      rcases (h1.and_frequently h2).exists with ⟨n, hn1, hn2⟩
      exact hn1 ⟨hn2, hmem⟩
    have hzero : draws P (S0 ×ˢ (univ : Set (Ortho k))) = 0 := by
      have h1 := ae_iff.mp hnot
      have hset : {ω : Draw k m | ¬ ω ∉ S0 ×ˢ (univ : Set (Ortho k))} =
          S0 ×ˢ (univ : Set (Ortho k)) := by
        ext ω
        simp
      rwa [hset] at h1
    have hprod : draws P (S0 ×ˢ (univ : Set (Ortho k))) = P.joint S0 := by
      change (P.joint.prod (frameLaw k)) (S0 ×ˢ univ) = P.joint S0
      rw [Measure.prod_prod, measure_univ, mul_one]
    rw [hprod] at hzero
    exact hS0_pos.ne' hzero
  have hev_N : ∀ᶠ n in atTop, N₀ ≤ n := Filter.eventually_ge_atTop N₀
  have hev_abs : ∀ᶠ n in atTop, (1 + P.mass.toReal) * side n ^ η ≤ side n ^ (η / 2) :=
    absorb_constant (half_lt_self hη)
  refine ((hev_N.and hev_abs).and_frequently hF_freq).mono fun n hn => ?_
  rcases hn with ⟨⟨hnN, hscale⟩, hFn⟩
  let p : Sample k m → ℝ≥0∞ := fun x => frameLaw k (Prod.mk x ⁻¹' E n)
  have hp_meas : Measurable p := measurable_frameSection (hE_meas n)
  let G : Set (Sample k m) := {x ∈ S0 | ENNReal.ofReal (side n ^ η) ≤ p x}
  have hG_meas : MeasurableSet G := hS0_meas.inter (hp_meas measurableSet_Ici)
  have hG_sub : G ⊆ {x |
      ENNReal.ofReal (side n ^ η) ≤
        frameLaw k {V | ENNReal.ofReal (side n ^ (U + η)) ≤ hyperMass P V n x} ∧
      1 / 2 ≤ frameLaw k {V | ENNReal.ofReal (side n ^ (H + η)) ≤
        P.σ x.1 {y | dist (proj hb x.1 V y) (proj hb x.1 V x.2) ≤ R * side n}}} := by
    intro x ⟨hxS0, hxp⟩
    refine ⟨hxp, ?_⟩
    have hsub : Prod.mk x ⁻¹' Ttail N₀ ⊆ Prod.mk x ⁻¹' T n := fun V hV => by
      simp only [Ttail, mem_preimage, mem_iInter] at hV
      exact hV n hnN
    exact hxS0.trans (measure_mono hsub)
  have hdraws_le : draws P (F n) ≤ P.joint G + ENNReal.ofReal (side n ^ η) * P.mass := by
    have hprod_eq : draws P (F n) = ∫⁻ x, frameLaw k (Prod.mk x ⁻¹' F n) ∂P.joint := by
      change (P.joint.prod (frameLaw k)) (F n) = _
      exact Measure.prod_apply (hF_meas n)
    rw [hprod_eq]
    have hpt : ∀ x : Sample k m,
        frameLaw k (Prod.mk x ⁻¹' F n) ≤
          G.indicator (1 : Sample k m → ℝ≥0∞) x + ENNReal.ofReal (side n ^ η) := by
      intro x
      by_cases hxG : x ∈ G
      · rw [Set.indicator_apply, if_pos hxG, Pi.one_apply]
        exact ((measure_mono (subset_univ _)).trans (le_of_eq measure_univ)).trans le_self_add
      · rw [Set.indicator_apply, if_neg hxG, zero_add]
        by_cases hxS0 : x ∈ S0
        · have hpre : Prod.mk x ⁻¹' F n = Prod.mk x ⁻¹' E n := by
            ext V; simp [F, hxS0]
          rw [hpre]
          have hnot : ¬ (ENNReal.ofReal (side n ^ η) ≤ p x) := fun hle => hxG ⟨hxS0, hle⟩
          exact (not_le.mp hnot).le
        · have hpre : Prod.mk x ⁻¹' F n = ∅ := by
            ext V; simp [F, hxS0]
          rw [hpre, measure_empty]
          exact zero_le
    calc ∫⁻ x, frameLaw k (Prod.mk x ⁻¹' F n) ∂P.joint
        ≤ ∫⁻ x, (G.indicator (1 : Sample k m → ℝ≥0∞) x + ENNReal.ofReal (side n ^ η)) ∂P.joint :=
          lintegral_mono hpt
      _ = (∫⁻ x, G.indicator (1 : Sample k m → ℝ≥0∞) x ∂P.joint) +
            ∫⁻ _x, ENNReal.ofReal (side n ^ η) ∂P.joint :=
          lintegral_add_left (measurable_const.indicator hG_meas) _
      _ = P.joint G + ENNReal.ofReal (side n ^ η) * P.mass := by
          rw [lintegral_indicator_one hG_meas, lintegral_const]
          rfl
  have hmass_ne_top : P.mass ≠ ∞ := measure_ne_top P.joint univ
  have hbudget : ENNReal.ofReal (side n ^ η) + ENNReal.ofReal (side n ^ η) * P.mass ≤
      ENNReal.ofReal (side n ^ (η / 2)) := by
    have hmul : ENNReal.ofReal (side n ^ η) + ENNReal.ofReal (side n ^ η) * P.mass =
        ENNReal.ofReal ((1 + P.mass.toReal) * side n ^ η) := by
      rw [ENNReal.ofReal_mul (add_nonneg zero_le_one ENNReal.toReal_nonneg),
        ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal hmass_ne_top,
        add_mul, one_mul, mul_comm P.mass]
    rw [hmul]
    exact ENNReal.ofReal_le_ofReal hscale
  have hG_ge : ENNReal.ofReal (side n ^ η) ≤ P.joint G := by
    have hcomb : ENNReal.ofReal (side n ^ η) + ENNReal.ofReal (side n ^ η) * P.mass ≤
        P.joint G + ENNReal.ofReal (side n ^ η) * P.mass :=
      hbudget.trans (hFn.trans hdraws_le)
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass_ne_top)).mp hcomb
  exact hG_ge.trans (measure_mono hG_sub)

end NullSections
