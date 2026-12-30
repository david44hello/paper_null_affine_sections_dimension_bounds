-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.TraceSetting
public import NullSections.InverseCover
public import NullSections.MinorCount
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Spatial rank along an extracted deep chain -/

/-- Extract the cost and its reference depth along the same subsequence. -/
theorem Slow.comp {J φ : ℕ → ℕ} {f : ℕ → ℝ} (hf : Slow J f) (hφ : StrictMono φ) :
    Slow (J ∘ φ) (f ∘ φ) :=
  fun ε hε ↦ hφ.tendsto_atTop.eventually (hf ε hε)

namespace MinorCount.Retained

variable {k m h : ℕ} (L : Retained k m h) (α : ℝ) {J : ℕ → ℕ} {B C : ℕ → ℝ}

/-- Both the partition of the support and the refinement of a joint ball
have fixed degree. The retained grid cost and the enlargement may vary. -/
theorem slow_coverCost {w a : ℕ → ℝ} (hJ : Tendsto J atTop atTop) (hB : Slow J B)
    (hw : Slow J w) (ha : Slow J a) :
    Slow J (fun n ↦ L.coverCost (B n) α (w n) (a n)) := by
  have hg : Slow J (fun n ↦ L.gridCost (B n) α) :=
    (Slow.add hJ (((Slow.const hJ 2).mul hB).mul (Slow.const hJ (L.frequency 1 α)))
      Slow.one).pow (m * k + m)
  have hd := (Slow.const hJ (2 * L.dimFactor)).mul ha
  have hr : Slow J (fun n ↦ refineCost k m (2 * L.dimFactor * a n)) :=
    (Slow.add hJ (((Slow.const hJ 2).mul hd).mul (Slow.const hJ (Real.sqrt m + 1)))
      Slow.one).pow (m * k + m)
  exact (hg.mul hw).mul hr

/-- The coefficient of the radius power in `Expansion.rank_cover`. -/
theorem slow_rankCost (hJ : Tendsto J atTop atTop) (hB : Slow J B) (hC : Slow J C) :
    Slow J (fun n ↦ L.coverCost (B n) α ((2 * B n + 1) ^ Fintype.card L.Index) 2 *
      C n ^ coverDegree k m α) := by
  have hw := (Slow.add hJ ((Slow.const hJ 2).mul hB) Slow.one).pow (Fintype.card L.Index)
  exact (L.slow_coverCost α hJ hB hw (Slow.const hJ 2)).mul (hC.pow (coverDegree k m α))

/-- The coefficient in `Expansion.shear_cover_uniform` is slow even for
a varying bound on the horizontal centers. -/
theorem slow_shearCost {Y : ℕ → ℝ} (hJ : Tendsto J atTop atTop) (hB : Slow J B)
    (hC : Slow J C) (hY : Slow J Y) :
    Slow J (fun n ↦ L.coverCost (B n) α (3 ^ L.entries.card) (3 + k * Y n) *
      C n ^ coverDegree k m α) := by
  have ha := Slow.add hJ (Slow.const hJ 3) ((Slow.const hJ k).mul hY)
  exact (L.slow_coverCost α hJ hB (Slow.const hJ (3 ^ L.entries.card)) ha).mul
    (hC.pow (coverDegree k m α))

end MinorCount.Retained

namespace TraceInduction

open MinorCount

variable {k m j h : ℕ} {R : ClassOf k m} {s B M θ z α : ℝ}

/-- The spatial rank input to `MomentSlow.contradiction_of_gridBands`.
Only the extracted tail needs expansions and a sample mass floor.
The two depths in the effective record coincide, so the ratio costs one. -/
theorem Setting.spatial_rank (H : Setting R j s B M θ z) (r : DeepChain R z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : Retained k m h} {σ : Fin (h + 1) ≃ L.Selected}
    {S : ℕ → Set (Point k m)} {B' C b ε ρ : ℕ → ℝ} {d : ℕ → ℕ}
    (hB : Slow (r.level ∘ φ) B') (hC : Slow (r.level ∘ φ) C)
    (hb : Slow (r.level ∘ φ) (fun n ↦ (b n)⁻¹))
    (hexp : ∀ᶠ n in atTop, Nonempty (L.Expansion σ (S n) (C n) (ε n) α))
    (hsupp : ∀ᶠ n in atTop, 1 ≤ B' n ∧ S n ⊆ Metric.closedBall 0 (B' n))
    (hmass : ∀ᶠ n in atTop, 0 < b n ∧ ENNReal.ofReal (b n) ≤ (r.Q (φ n)).tests (S n))
    (hr : ∀ᶠ n in atTop, ρ n = side (d n) ∧ d n ≤ r.level (φ n) ∧ ε n ≤ ρ n) :
    ∃ W : ℕ → ℝ, Slow (r.level ∘ φ) W ∧ ∀ᶠ n in atTop,
      0 ≤ (r.Q (φ n)).avgBallSup (d n) ∧
      (r.Q (φ n)).avgBallSup (d n) ≤ W n * ρ n ^ (z - m - θ + h + 1) := by
  obtain ⟨D, _, hscale⟩ := H.scale r
  obtain ⟨A, hA, hrec⟩ := r.effective_record M 1
  have hJ := r.tendsto_level.comp hφ.tendsto_atTop
  have hK := L.slow_rankCost α hJ hB hC
  have hW := ((hK.mul (Slow.const hJ D)).mul ((hA.comp hφ).pow 2)).mul hb
  refine ⟨_, hW, ?_⟩
  filter_upwards [hexp, hsupp, hmass, hr, hφ.tendsto_atTop.eventually hrec]
    with n he hs hm hd hrecord
  obtain ⟨e⟩ := he
  obtain ⟨hρ, hdepth, hε⟩ := hd
  rw [hρ] at hε ⊢
  have hc := e.rank_cover (zero_le_one.trans hs.1) hs.2 (side_pos _) (side_le_one _) hε
  have hprod := hrecord.2 (d n) (by simpa only [one_mul] using hdepth) (d n)
  rw [div_self (side_pos _).ne', Real.one_rpow, max_self, mul_one] at hprod
  have hx := (r.Q (φ n)).avgBallSup_nonneg (d n)
  refine ⟨hx, ?_⟩
  simpa only [Function.comp_apply, div_eq_mul_inv] using
    (hscale (φ n) (d n)).spatial_le hc hx hm.1 hm.2 hprod

end TraceInduction

end NullSections
