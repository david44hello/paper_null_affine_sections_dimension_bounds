-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.TraceRegion
public import NullSections.JetRows

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction
open MinorCount MomentAssemble MinorAlgebra

variable {k m j d : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u : ℕ → ℝ} (hu : Window r d u) (a : Fin m) (L : List (Fin m))

/-- The two ranges of squared bands on the good set, with the coarse part
controlled pointwise by the spatial ball mass. The constants are uniform in
the localized weight, the grid and the exceptional set. -/
def GridControl (B α : ℝ) : Prop :=
  ∀ {h : ℕ} (P : Retained k m h) (σ : Fin (h + 1) ≃ P.Selected)
    {φ : ℕ → ℕ} (Y E : ℕ → ℝ) (S : ℕ → Set (Tests k m)) (β : ℝ),
    StrictMono φ → Slow (r.level ∘ φ) Y → Slow (r.level ∘ φ) E →
    ∃ C K : ℕ → ℝ, Slow (r.level ∘ φ) C ∧ Slow (r.level ∘ φ) K ∧
      ∀ᶠ n in atTop, 0 ≤ K n ∧ ∀ (ε H : ℝ) (t : ℕ),
      1 ≤ Y n → MeasurableSet (S n) → S n ⊆ region (r.Q (φ n)) B →
      S n ⊆ Metric.closedBall 0 (Y n) → P.Expansion σ (S n) (E n) ε β →
      ε ≤ H → t ≤ r.level (φ n) →
      ∀ (g : PlaneGrid (Metric.closedBall (0 : NullSections.E k) (Y n)) (Y n) (side t))
        (w : Weight k m) (F : Set (Tests k m)), MeasurableSet F →
      GridBands ((r.Q (φ n)).tests.restrict (S n \ F)) g (ActualRank.T hu a L (φ n))
        Prod.fst w.val (k+1) h H α (a :: L).length (C n)
        (K n * (r.Q (φ n)).avgBallSup t * side t ^ (-(m:ℝ) - (a :: L).length))

/-- A common measurable cost certifies expansion for one row at any two
tests where that cost is small. -/
def RowControl (r : DeepChain R z) (u : ℕ → ℝ) (L : List (Fin m)) : Prop :=
  ∃ (G : ℕ → Weight k m → Tests k m → ℝ) (K : ℕ → ℝ) (β : ℝ),
    (∀ i w, Measurable (G i w)) ∧ MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) G ∧
    Slow r.level K ∧ 0 < β ∧ ∀ᶠ i in atTop, 0 ≤ K i ∧
    ∀ (w : Weight k m) (x y : Tests k m) (A : ℝ), 1 ≤ A →
      A < (side (r.level i))⁻¹ → G i w x ≤ A → G i w y ≤ A → dist x y ≤ 1 →
      (∀ c, |JetRows.coeff (r.Q i) w.val L (u i) x c| ≤ K i * A) ∧
      |trace r u L i w y - trace r u L i w x -
        ∑ c, JetRows.coeff (r.Q i) w.val L (u i) x c * (coord y c - coord x c)| ≤
        K i * A * dist x y ^ (1 + β)

private theorem dyadic_depth {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (J : ℕ) :
    ∃ t ≤ J, side J ^ ρ ≤ side t ∧ side t ≤ 2 * side J ^ ρ := by
  obtain ⟨t, ht, ht'⟩ := moment_dyadic_radius (side_pos J) (side_le_one J) hρ
  refine ⟨t,?_,ht,ht'⟩
  have h : side J ≤ side t := by
    simpa using (Real.rpow_le_rpow_of_exponent_ge (side_pos J) (side_le_one J) hρ').trans ht
  by_contra! hlt
  apply h.not_gt
  simp only [side,zpow_neg,zpow_natCast,← inv_pow]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt

private theorem slow_below_inverse {J : ℕ → ℕ} {A : ℕ → ℝ}
    (hJ : Tendsto J atTop atTop) (hA : Slow J A) :
    ∀ᶠ i in atTop, A i < (side (J i))⁻¹ := by
  filter_upwards [hA (1/2) (by norm_num),
    hJ.eventually (tendsto_side.eventually (gt_mem_nhds zero_lt_one))] with i hi hs
  refine (le_abs_self _).trans_lt (hi.trans_lt ?_)
  rw [Real.rpow_neg (side_pos _).le]
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (side_pos _) _) (side_pos _)).mpr
    (by simpa using Real.rpow_lt_rpow_of_exponent_gt (side_pos (J i)) hs (show (1/2:ℝ) < 1 by norm_num))

/-- A maximal minor cannot coexist with both the grid estimate and the
small extensions on a subsequence of positive mass. -/
theorem no_selected (H : Setting R j s B M θ z)
    (horder : ((a :: L).length : ℝ) < (z-θ)/2-m)
    (hg : GridControl hu a L B ((z-θ)/2-m)) {h : ℕ} (hh : h ≤ k)
    {cols : Fin h → Fin k}
    (hext : MaxRank.GlobalExtensions r.level (fun i ↦ (r.Q i).tests) (ActualRank.V hu a L) cols)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {W : ℕ → Fin (h+1) → Weight k m} {S : ℕ → Set (Tests k m)} {b : ℕ → ℝ}
    (hb : Slow (r.level ∘ φ) (fun n ↦ (b n)⁻¹))
    (hS : ∀ n, 0 < b n ∧ MeasurableSet (S n) ∧ S n ⊆ region (r.Q (φ n)) B ∧
      ENNReal.ofReal (b n) ≤ (r.Q (φ n)).tests (S n) ∧
      ∀ x ∈ S n, b n ≤ |ActualRank.V hu a L (φ n) (W n 0) x none| ∧
        b n ≤ |(minor (MaxRank.rows (ActualRank.V hu a L) (φ n) (W n) x) cols).det|)
    {P : Retained k m h} {σ : Fin (h + 1) ≃ P.Selected} {C : ℕ → ℝ} {β e : ℝ}
    (he : 0 < e) (hC : Slow (r.level ∘ φ) C)
    (hexp : ∀ᶠ n in atTop, Nonempty
      (P.Expansion σ (S n) (C n) (side (r.level (φ n)) ^ e) β)) : False := by
  let J := r.level ∘ φ
  have hJ : Tendsto J atTop atTop := r.tendsto_level.comp hφ.tendsto_atTop
  obtain ⟨κ,hκ,hext'⟩ := ThinSets.of_globalExtensions (r := r) hext
  let c := min 1 e
  have hc : 0 < c := lt_min one_pos he
  have hi : 0 ≤ ((a :: L).length : ℝ) := Nat.cast_nonneg _
  obtain ⟨ρ,δ,hp⟩ := exists_moment_powers (Nat.cast_nonneg k) hc hκ hi horder
  choose t ht ht' using fun n ↦ dyadic_depth hp.rho_pos (hp.rho_lt.le.trans (min_le_left 1 e)) (J n)
  obtain ⟨Y,hY,hsupp⟩ := H.region_radius r
  have hy := hY.comp hφ
  have hsupport : ∀ᶠ n in atTop, 1 ≤ Y (φ n) ∧ S n ⊆ Metric.closedBall 0 (Y (φ n)) := by
    filter_upwards [hφ.tendsto_atTop.eventually hsupp] with n hn
    exact ⟨hn.1,(hS n).2.2.1.trans hn.2.2⟩
  have hside (n : ℕ) : side (J n) ^ e ≤ side (J n) ^ c :=
    Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) (min_le_right _ _)
  have hrad (n : ℕ) : side (J n) ^ c ≤ side (t n) :=
    (Real.rpow_le_rpow_of_exponent_ge (side_pos _) (side_le_one _) hp.rho_lt.le).trans (ht' n).1
  obtain ⟨U,hU,hrank⟩ := H.spatial_rank r hφ hy hC hb hexp hsupport
    (Eventually.of_forall fun n ↦ ⟨(hS n).1,(hS n).2.2.2.1⟩)
    (ρ := side ∘ t) (d := t) (Eventually.of_forall fun n ↦ ⟨rfl,ht n,(hside n).trans (hrad n)⟩)
  obtain ⟨V,K,hV,hK,hband⟩ := hg P σ (Y ∘ φ) C S β hφ hy hC
  let w := fun n ↦ clip (W n 0) (Y (φ n))
  refine MomentSlow.contradiction_of_gridBands
    (μ := fun n ↦ (r.Q (φ n)).tests) (S := S)
    (T := fun n ↦ ActualRank.T hu a L (φ n)) (φ := fun n ↦ (w n).val)
    (R := side ∘ t) (X := fun n ↦ (r.Q (φ n)).avgBallSup (t n))
    hJ hp hi horder (m := (m:ℝ)) (z := z) (θ := θ) rfl hh (Nat.lt_succ_self k)
    hy hV hK hU hb hb (Eventually.of_forall ht') ?_ hrank ?_
  · filter_upwards [hφ.tendsto_atTop.eventually hsupp] with n hn
    obtain ⟨hb',hm,_,hmass,hmain⟩ := hS n
    refine ⟨hb',?_,?_⟩
    · exact (ENNReal.toReal_ofReal hb'.le).symm.le.trans
        (ENNReal.toReal_mono (measure_ne_top _ _) hmass)
    filter_upwards [ae_restrict_mem hm] with x hx
    change b n ≤ |ActualRank.T hu a L (φ n) x (clip (W n 0) (Y (φ n))).val|
    rw [clip_T hu a L H _ hn.2.1]
    exact (hmain x hx).1
  filter_upwards [hsupport,hexp,hband,hφ.tendsto_atTop.eventually hext'] with n hs hE hband' hextn
  obtain ⟨hb',hm,hreg,_,hmain⟩ := hS n
  obtain ⟨E⟩ := hE
  let g := PlaneGrid.ofClosedBall k (side_pos (t n)) ((side_le_one _).trans hs.1)
  obtain ⟨F,hF,hFmass,hthin⟩ := hextn (ActualRank.T hu a L (φ n)) (fun _ _ ↦ rfl)
    _ _ g (w n) (W n) (k+1)
  refine ⟨hs.1,hband'.1,hb',_,g,Prod.fst,fun j ↦ (W n j).val,cols,F,
    clip_support _ _,hFmass,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem (hm.diff hF)] with x hx
    exact (hmain x hx.1).2
  · filter_upwards [ae_restrict_mem (hm.diff hF)] with x hx
    exact hthin x hx.2
  exact hband'.2 _ _ (t n) hs.1 hm hreg hs.2 E (hside n) (ht n) g (w n) F hF


/-- If the next gain failed, a maximal minor would allow the same retained
coordinates to work throughout an extracted sequence. -/
theorem gain_of_controls (H : Setting R j s B M θ z)
    (horder : ((a :: L).length : ℝ) < (z-θ)/2-m)
    (hg : GridControl hu a L B ((z-θ)/2-m))
    (hr : RowControl r u L)
    (hsq : MaxRank.SlowSquare r.level (fun i ↦ (r.Q i).tests) (trace r u (a :: L)))
    (prev : Gain r u L) : Gain r u (a :: L) := by
  by_contra hfail
  obtain ⟨G,K,β,hGm,hG,hK,hβ,hreg⟩ := hr
  obtain ⟨c,hc,h,hh,cols,hcols,_,_,hext,φ,W,S,b,A,hφ,hb,hA,hgood⟩ :=
    ActualRank.select_good_of_trace hu a L H prev hfail
      (P := fun i ↦ region (r.Q i) B) (fun i ↦ region_measurable (r.valid H.common i))
      (fun i ↦ region_ae (r.valid H.common i)) hGm hG hsq
  obtain ⟨P,σ,del⟩ := ExpansionMinor.exists_deletion a cols hcols
  have hJ := r.tendsto_level.comp hφ.tendsto_atTop
  have hC := ExpansionMinor.slow_cost h hJ ((hK.comp hφ).mul hA) hb
  refine no_selected hu a L H horder hg hh hext hφ (W := W) (S := S) hb ?_
    (P := P) (σ := σ) (β := β) (half_pos hc) hC ?_
  · intro n
    obtain ⟨h₁,_,_,h₂,h₃,h₄,h₅⟩ := hgood n
    exact ⟨h₁,h₂,h₃,h₄,fun x hx ↦ ⟨(h₅ x hx).1,(h₅ x hx).2.1⟩⟩
  filter_upwards [hφ.tendsto_atTop.eventually hreg, slow_below_inverse hJ hA] with n hn hsmall
  obtain ⟨hpos,ha,_,_,_,_,hx⟩ := hgood n
  let f := fun x t ↦ trace r u L (φ n) (W n t) x
  let D := fun x ↦ Matrix.of (fun t ↦ JetRows.coeff (r.Q (φ n)) (W n t).val L (u (φ n)) x)
  have hw (x) (hx' : x ∈ S n) (t) := (hx x hx').2.2 t
  refine ⟨del.expansion (f := f) (G := D)
    (V := MaxRank.rows (ActualRank.V hu a L) (φ n) (W n))
    (mul_nonneg hn.1 (zero_le_one.trans ha)) hβ hpos
    (fun x hxp t ↦ (hw x hxp t).1) ?_ ?_ ?_ ?_ (fun x hxp ↦ (hx x hxp).2.1)⟩
  · intro x hxp t i
    exact (hn.2 (W n t) x x (A n) ha hsmall (hw x hxp t).2 (hw x hxp t).2
      (by simp)).1 i
  · intro x hxp y hyp hxy t
    exact (hn.2 (W n t) x y (A n) ha hsmall (hw x hxp t).2 (hw y hyp t).2 hxy).2
  · intro x _ t
    exact JetRows.coeff_inr hu a L _ (W n t) x
  · intro x _ t l
    exact JetRows.coeff_inl hu a L H _ (W n t) l x

end TraceInduction

end NullSections
