-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.WeightedTrace
public import NullSections.MaxRank

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction

variable {k m : ℕ} {z α : ℝ} {R : ClassOf k m}

abbrev Weight (k m : ℕ) :=
  {w : Z k m → ℝ // Measurable w ∧ ∀ x, |w x| ≤ 1}

def unitWeight (k m : ℕ) : Weight k m := ⟨fun _ ↦ 1,measurable_const,fun _ ↦ by simp⟩

theorem weight_integrable (Q : Chart k m) (w : Weight k m) : Integrable w.val Q.avg :=
  Integrable.of_bound w.property.1.aestronglyMeasurable 1 (ae_of_all _ w.property.2)

/-- One time is used across all rows of a minor. -/
def Window (r : DeepChain R z) (j : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ i, u i ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2)

theorem Window.pos {r : DeepChain R z} {j : ℕ} {u : ℕ → ℝ}
    (h : Window r j u) (i : ℕ) : 0 < u i :=
  (pow_pos (side_pos _) _).trans_le (h i).1

def trace (r : DeepChain R z) (u : ℕ → ℝ) (L : List (Fin m)) (i : ℕ)
    (w : Weight k m) (p : Tests k m) :=
  (r.Q i).weightedTrace w.val L (u i) p.1 p.2

def Gain (r : DeepChain R z) (u : ℕ → ℝ) (L : List (Fin m)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ w : Weight k m,
    (∫ p, |trace r u L i w p| ∂(r.Q i).tests) ≤ side (r.level i)^c

def Step (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ (r : DeepChain R z) (j : ℕ), 0 < j → j < k+m → 2*(j:ℝ) < α →
    ∀ u, Window r j u → ∀ (L : List (Fin m)) (a : Fin m),
      L.length < 2*j → Gain r u L → Gain r u (a::L)

theorem gain_nil (h : DeepZero R z) (r : DeepChain R z)
    {u : ℕ → ℝ} {j : ℕ} (hu : Window r j u) : Gain r u [] := by
  obtain ⟨c,hc,hh⟩ := h.weightedHeatZero r j
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with i hi w
  simp only [trace, (r.Q i).weightedTrace_nil (weight_integrable _ w) (hu.pos i)]
  exact hi _ (hu i) w.val (ae_of_all _ w.property.2)

theorem Step.gain (h : Step R z α) (h0 : DeepZero R z)
    (r : DeepChain R z) (j : ℕ) (hj : 0 < j) (hj' : j < k+m) (ha : 2*(j:ℝ)<α)
    {u : ℕ → ℝ} (hu : Window r j u) (L : List (Fin m)) (hl : L.length ≤ 2*j) :
    Gain r u L := by
  induction L with
  | nil => exact gain_nil h0 r hu
  | cons a L ih =>
    simp only [List.length_cons] at hl
    exact h r j hj hj' ha u hu L a (by omega) (ih (by omega))

/-- A diagonal sequence through the windows turns nonuniform failure
into failure for one fixed time sequence, without enlarging the row space. -/
theorem uniform_window (r : DeepChain R z) (j : ℕ) (f : ℕ → ℝ → ℝ)
    (h : ∀ u, Window r j u → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, f i (u i) ≤ side (r.level i)^c) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2), f i t ≤ side (r.level i)^c := by
  classical
  by_contra hf
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  have hbad (n : ℕ) : ∃ᶠ i in atTop,
      ∃ t ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2), side (r.level i) ^ e n < f i t := by
    by_contra hno
    apply hf
    refine ⟨e n,hp n,?_⟩
    filter_upwards [not_frequently.mp hno] with i hi t ht using
      le_of_not_gt (fun h ↦ hi ⟨t,ht,h⟩)
  obtain ⟨φ,hφ,he⟩ := extraction_forall_of_frequently hbad
  choose v hv hv' using he
  let u := Function.extend φ v (fun i ↦ side (r.level i)^2)
  have heq (n : ℕ) : u (φ n) = v n := hφ.injective.extend_apply v _ _
  have hw : Window r j u := by
    intro i
    by_cases hi : ∃ n, φ n = i
    · obtain ⟨n,rfl⟩ := hi
      rw [heq]
      exact hv n
    rw [show u i = side (r.level i)^2 from Function.extend_apply' _ _ _ hi]
    exact ⟨pow_le_pow_left₀ (side_pos _).le (side_antitone (Nat.le_add_right _ _)) _,le_rfl⟩
  obtain ⟨c,hc,ht⟩ := h u hw
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,h₁,h₂⟩ := ((hφ.tendsto_atTop.eventually ht).and
    (hlim.eventually (gt_mem_nhds hc))).exists
  rw [heq] at h₁
  exact (hv' n).not_ge (h₁.trans
    (Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) (le_of_lt h₂)))

theorem Step.positive (h : Step R z α) (h0 : DeepZero R z) :
    PositiveOrders R z α := by
  apply HeatTraceGains.positiveOrders
  intro r j hj hj' ha L hl
  apply uniform_window r j (fun i t ↦ (r.Q i).heatTraceL1 L t)
  intro u hu
  obtain ⟨c,hc,hg⟩ := h.gain h0 r j hj hj' ha hu L hl.le
  refine ⟨c,hc,?_⟩
  filter_upwards [hg] with i hi
  simpa only [trace,unitWeight,Chart.weightedTrace_one,Chart.heatTraceL1] using hi (unitWeight k m)

end TraceInduction

end NullSections
