-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ShadeSource
public import NullSections.MeanEnergy
public import NullSections.MeanLines
public import NullSections.TubeLevel
public import NullSections.SlopeNet

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace Shading

/-- Use the level estimate only for small radii. At larger radii the
bounded amplitude alone suffices, after increasing the constant. -/
theorem SeparatedTubes.mean (h : SeparatedTubes) {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧ Mean 2 r κ := by
  obtain ⟨β,κ,δ,D,hκ,hδ,hD,hgap,hlevel⟩ := h.input.level_of_net hr slope_net dense_tube
  let C := max (max 8 D) (4 / δ ^ κ)
  have h8 : 8 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hd : D ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC := hD.trans_le hd
  refine ⟨κ,hκ,mean_of_energy hgap hC ?_⟩
  intro t M ht ht₁ hM f hf hbound
  rcases le_or_gt t δ with hsmall|hlarge
  · have hb := hlevel t M ht hsmall ht₁ hM f hf hbound
    have hh := mean_le ht hM (Real.rpow_pos_of_pos ht κ) (by positivity : 0 ≤ D * t ^ (-β))
      f hf hbound hb
    refine hh.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) <;> gcongr
  · refine (mean_le_trivial ht hM f hbound).trans
      (le_add_right (ENNReal.ofReal_le_ofReal ?_))
    have hδ' : 4 ≤ C * δ ^ κ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hδ κ)).mp (le_max_right _ _)
    calc
      _ ≤ C * δ ^ κ * M := by gcongr
      _ ≤ C * t ^ κ * M := by gcongr
      _ = C * M * t ^ κ := by ring

open FlagShear.Plan

variable {k j : ℕ} {s : ℝ}

/-- The ordinary graph estimate uses the first moment only. -/
theorem SeparatedTubes.matrix_zero (h : SeparatedTubes) (hj : 1 ≤ j) (hjk : j < k)
    (hs : ((2:ℕ):ℝ)+j < s) : MatrixZero k 2 j s := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨κ,hκ,hh⟩ := h.mean (show 0 < s - (((2:ℕ):ℝ)+1) by linarith)
  intro B M C hB hM _ z hz
  have hk : 1 ≤ k := by omega
  have hm : 1 ≤ (2:ℕ) := by decide
  obtain ⟨N,hc⟩ := large_common k 2 j s B M C (le_trans (by positivity) hs.le) hM
  obtain ⟨p,hp⟩ := params_of_power (m := 2) hs hj hz hκ
  obtain ⟨l,hl⟩ := exists_nat_gt ((z-(((2:ℕ):ℝ)+(j:ℝ)))/2)
  have hlo : (s-(((2:ℕ):ℝ)+(j:ℝ)))/2 < l := by linarith
  have hD : 1 ≤ B+j := by linarith
  have he := graph_first_of_mean (m := 2) (j := j) (B := B) hh hk hm hj hc.pos hD p hlo hp
  exact deep_zero_of_bands (graph_construction hk hm hj hB hc (fun _ _ hξ ↦ hξ.1.2.1)
    p l hl DeepChain.large_support he) le_rfl hc.pos hc.valid

theorem SeparatedTubes.gain (h : SeparatedTubes) (hj : 1 ≤ j) (hjk : j < k)
    (hs : ((2:ℕ):ℝ)+j < s) : MatrixGain k 2 j s :=
  MatrixZero.full_gain (h.matrix_zero hj hjk hs) (by omega) (by decide)
    (le_trans (by positivity) hs.le)

end Shading

/-- Theorem 1.1 in codimension two. For compact K and integer 1 ≤ j < k,
assume the separated-cylinder consequence of Guth, Wang and Zahl, Theorem 1.1
and Remark 1.2. The point bound holds for almost every direction. -/
theorem null_sections_shading {k j : ℕ} (K : Set (E (2+k))) (hK : IsCompact K)
    (hj : 1 ≤ j) (hjk : j < k) (shade : Shading.SeparatedTubes) :
    ∀ᵐ V ∂grassmannian (2+k) k (Nat.le_add_left k 2),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (2+(j:ℝ)) ((2+(dimH K).toReal)/2)) := by
  simpa only [Nat.cast_ofNat] using
    (points_of_gain K hK (show 1 ≤ (2:ℕ) by decide) hj hjk
      (fun _ hx _ ↦ shade.gain hj hjk hx))

end NullSections
