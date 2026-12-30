-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.RefineFrames
public import NullSections.CapLower

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b l j : ℕ} {d : ℝ} {P : Chart k m}

private theorem measurable_lower {Ω : Type} [MeasurableSpace Ω] {q : Ω → ℕ → ℝ}
    (hq : Measurable q) (c : ℝ) :
    MeasurableSet {ω | Lower (massRate (q ω)) c} :=
  measurable_above (fun ω => massRate (q ω)) (fun _ _ => c)
    (fun n => measurable_rate hq n) (fun _ => measurable_const)

private theorem allScaleBallBound_mono {μ : Measure (Z k m)} {s M A : ℝ}
    (h : AllScaleBallBound μ s M) (hMA : M ≤ A) :
    AllScaleBallBound μ s A := by
  first
  | (intro a b c d; exact (h a b c d).trans (by gcongr))
  | (intro a b c; exact (h a b c).trans (by gcongr))
  | (intro a b; exact (h a b).trans (by gcongr))
  | (intro a b c d e; exact (h a b c d e).trans (by gcongr))
  | (intro a b c; rcases c with ⟨c1, c2⟩; exact (h a b ⟨c1, c2⟩).trans (by gcongr))
  | (intro a b c; rcases b with ⟨b1, b2⟩; exact (h a ⟨b1, b2⟩ c).trans (by gcongr))

/-- The facts about D(l) = m + dens k l d after (5.1): D(l) is at least S(l) and at most m + l,
D(k) = m + 2d, and D(l-1) = (1-2/l) D(l) + (2/l) S(l). -/
theorem dens_facts (hk : 3 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k) (hd : 0 ≤ d) (hdk : d < (k:ℝ)/2) :
    ind k l d ≤ dens k l d ∧ dens k l d ≤ l ∧ dens k k d = 2*d ∧
    dens k (l-1) d = (1-2/(l:ℝ))*dens k l d + 2/(l:ℝ)*ind k l d := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlk' : (l : ℝ) ≤ k := by exact_mod_cast hlk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hl0 : (0 : ℝ) < l := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk0
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1
  have hl_ne : (l : ℝ) ≠ 0 := ne_of_gt hl0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : dens k l d - ind k l d =
        (l : ℝ) * (d * ((k : ℝ) - 1) + ((k : ℝ) - 2 * d) * ((k : ℝ) - l)) /
          ((k : ℝ) * ((k : ℝ) - 1)) := by
      unfold dens ind loss
      field_simp
      ring
    have hnn : 0 ≤ dens k l d - ind k l d := by
      rw [h1]
      exact div_nonneg
        (mul_nonneg (le_of_lt hl0)
          (add_nonneg (mul_nonneg hd (le_of_lt hk1))
            (mul_nonneg (by linarith) (by linarith))))
        (mul_nonneg (le_of_lt hk0) (le_of_lt hk1))
    linarith
  · have h2 : (l : ℝ) - dens k l d =
        ((k : ℝ) - 2 * d) * (((k : ℝ) - l) * ((k : ℝ) - 1) + (l : ℝ) * ((l : ℝ) - 1)) /
          ((k : ℝ) * ((k : ℝ) - 1)) := by
      unfold dens loss
      field_simp
      ring
    have hnn : 0 ≤ (l : ℝ) - dens k l d := by
      rw [h2]
      exact div_nonneg
        (mul_nonneg (by linarith)
          (add_nonneg (mul_nonneg (by linarith) (le_of_lt hk1))
            (mul_nonneg (le_of_lt hl0) (by linarith))))
        (mul_nonneg (le_of_lt hk0) (le_of_lt hk1))
    linarith
  · unfold dens loss
    field_simp
    ring
  · have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by simp [Nat.cast_sub hl]
    unfold dens ind loss
    rw [hl_sub]
    field_simp
    ring

/-- One step of the recursion for the conditional averages, from l free columns to l - 1. -/
theorem dens_step (line : LineProjection) (setup : Setup P j d) (hl : 4 ≤ l) (hlk : l ≤ k)
    (hp : 0 < ind k l d) (h : ∀ᵐ ω ∂draws P, Lower (qRate P ω l) ((m:ℝ)+dens k l d)) :
    ∀ᵐ ω ∂draws P, Lower (qRate P ω (l-1)) ((m:ℝ)+dens k (l-1) d) := by
  have hslice : SliceLaw P j (loss k d) := setup_slice setup
  obtain ⟨hm, hk, hj, hjd, hdk, family⟩ := setup
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg j) hjd
  obtain ⟨hind_le, _, _, hrec⟩ := dens_facts hk (by omega : 1 ≤ l) hlk hd hdk
  have hD : (1 - 2 / (l : ℝ)) * dens k l d + 2 / (l : ℝ) * ind k l d ≤ (l : ℝ) - 1 := by
    have hle := (dens_facts hk (by omega : 1 ≤ l - 1) (by omega : l - 1 ≤ k) hd hdk).2.1
    have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ l)]
    linarith
  have hf := cap_lower hm hd family (by omega : 1 ≤ l) hlk
  rcases eq_or_lt_of_le hlk with hlk_eq | hlt
  · subst l
    have hExt : Extended P := by
      obtain ⟨B, _, _, hB, _, _, _, _, hξ, hz, _, _⟩ := family.chart
      exact ⟨B, hB, hξ, hz⟩
    have hcol := chart_column line hm (by omega : 3 ≤ k) hp hind_le hD P hslice hExt
    filter_upwards [hcol, h, hf] with ω hcolω hqω hfω
    have hq_eq : massRate (chartMasses P ω.1).1 = qRate P ω k := by
      funext n
      simp [massRate, chartMasses, qRate, Qcell]
    have hf_eq : massRate (chartMasses P ω.1).2.1 = fRate P ω k := by
      funext n
      simp [massRate, chartMasses, fRate, Fcell]
    rw [hq_eq, hf_eq] at hcolω
    rw [hrec]
    exact hcolω hqω hfω
  · let S : Set (Profile × (ℕ → ℝ)) :=
      {z | Lower (massRate z.1.1) ((m : ℝ) + dens k l d) →
           Lower (massRate z.1.2.1) ((m : ℝ) + ind k l d) →
           Lower (massRate z.2) ((m : ℝ) + dens k (l - 1) d)}
    have hS : MeasurableSet S := by
      have hEq : S =
          {z : Profile × (ℕ → ℝ) | Lower (massRate z.1.1) ((m : ℝ) + dens k l d)}ᶜ ∪
          ({z : Profile × (ℕ → ℝ) | Lower (massRate z.1.2.1) ((m : ℝ) + ind k l d)}ᶜ ∪
           {z : Profile × (ℕ → ℝ) | Lower (massRate z.2) ((m : ℝ) + dens k (l - 1) d)}) := by
        ext z
        simp only [S, mem_union, mem_compl_iff, mem_setOf_eq, imp_iff_not_or]
      rw [hEq]
      exact (measurable_lower (measurable_fst.comp measurable_fst) _).compl.union
        ((measurable_lower (measurable_fst.comp (measurable_snd.comp measurable_fst)) _).compl.union
          (measurable_lower measurable_snd _))
    have href := refine_frames family hj hlt (by omega : l - 1 < l) S hS fun R hR hExt => by
      have hcol := chart_column line hm (by omega : 3 ≤ l) hp hind_le hD R hR hExt
      filter_upwards [hcol] with ω hcolω
      intro hqω hfω
      change Lower (qRate R ω (l - 1)) ((m : ℝ) + dens k (l - 1) d)
      rw [hrec]
      exact hcolω hqω hfω
    let T : Set (Draw k m) := {ω | Lower (qRate P ω (l - 1)) ((m : ℝ) + dens k (l - 1) d)}
    have hT : MeasurableSet T :=
      measurable_lower (measurable_fst.comp (measurable_frameMasses P (by omega : l - 1 < k)))
        ((m : ℝ) + dens k (l - 1) d)
    have hnested : ∀ᵐ ω ∂draws P, ∀ᵐ V ∂frameLaw l, (ω.1, ω.2 * extendOrtho hlt.le V) ∈ T := by
      filter_upwards [href, h, hf] with ω hω hqω hfω
      filter_upwards [hω] with V hV
      exact hV hqω hfω
    exact frame_ae P hlt.le (measurable_extendOrtho hlt.le) frame_right T hT hnested

/-- Section 5, conditional averages. The recursion runs from l = k down to l = b. -/
theorem dens_lower (line : LineProjection) (setup : Setup P j d) (hb : 3 ≤ b) (hbk : b ≤ k)
    (hp : 0 < ind k b d) :
    ∀ᵐ ω ∂draws P, Lower (qRate P ω b) ((m:ℝ)+dens k b d) := by
  have ⟨_, hk, _, hjd, hdk, family⟩ := setup
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg j) hjd
  have hbase : ∀ᵐ ω ∂draws P, Lower (qRate P ω k) ((m : ℝ) + dens k k d) := by
    have hdens_k : dens k k d = 2 * d := (dens_facts hk (by omega : 1 ≤ k) le_rfl hd hdk).2.2.1
    rw [hdens_k]
    obtain ⟨_, M, _, _, hM, _, _, _, _, _, havg, _⟩ := family.chart
    let A : ℝ := max M (P.avg univ).toReal
    have hs : 0 ≤ (m : ℝ) + 2 * d := add_nonneg (Nat.cast_nonneg m) (mul_nonneg (by norm_num) hd)
    have hA : 0 ≤ A := le_trans (le_of_lt hM) (le_max_left _ _)
    have hmass : P.avg univ ≤ ENNReal.ofReal A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P.avg univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hg : AllScaleBallBound P.avg ((m : ℝ) + 2 * d) A :=
      allScaleBallBound_mono havg (le_max_left _ _)
    filter_upwards [lift_draw P.q_pos_ae_all] with ω hpos
    intro ε hε
    have habs : ∀ᶠ n in atTop,
        (A * (Real.sqrt (max k m) + 1) ^ ((m : ℝ) + 2 * d)) * side n ^ ((m : ℝ) + 2 * d) ≤
          side n ^ (((m : ℝ) + 2 * d) - ε) :=
      absorb_constant (by linarith)
    filter_upwards [habs, eventually_gt_atTop 0] with n hn hn0
    have hq_k : qRate P ω k n = rate n (P.q n ω.1) := by
      simp [qRate, Qcell]
    rw [hq_k, le_rate_iff hn0 (hpos n)]
    exact (cube_growth hs hA hmass hg n ω.1.2).trans hn
  have hind_mono : ∀ l, b ≤ l → 0 < ind k l d := by
    intro l hbl
    have hbl' : (b : ℝ) ≤ l := by exact_mod_cast hbl
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : 0 ≤ 1 - d / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk0]
      linarith
    have hle : ind k b d ≤ ind k l d := by
      unfold ind
      nlinarith
    linarith
  have hind : ∀ t : ℕ, t ≤ k - b →
      ∀ᵐ ω ∂draws P, Lower (qRate P ω (k - t)) ((m : ℝ) + dens k (k - t) d) := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using hbase
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := dens_step line setup (by omega : 4 ≤ k - t) (by omega : k - t ≤ k)
        (hind_mono (k - t) (by omega : b ≤ k - t)) hprev
      have hsub : k - t - 1 = k - (t + 1) := by omega
      rwa [hsub] at hstep
  have hfinal := hind (k - b) le_rfl
  have hkb : k - (k - b) = b := by omega
  rwa [hkb] at hfinal

end NullSections
