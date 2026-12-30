-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.RankFinish
public import NullSections.HeatProduct
public import NullSections.GridLocal
public import NullSections.GridSquare

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction

open MinorCount

variable {k m j d : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u : ℕ → ℝ}

/-- Use the mixed-derivative estimate in both ranges. Only the middle
range uses the retained coordinates and thus the power of the grid side. -/
theorem Setting.grid_control (H : Setting R j s B M θ z) (hu : Window r d u)
    (a : Fin m) (L : List (Fin m)) : GridControl hu a L B ((z-θ)/2-m) := by
  obtain ⟨D,hD,hscale⟩ := H.scale r
  obtain ⟨A,hA,hheat⟩ := H.heat_product hu
  obtain ⟨C,hC,hgrid⟩ := grid_square H.hk H.hm H.hB H.common.pos θ z (a :: L)
  obtain ⟨K,hK,hbands⟩ := gridBands_of_lintegral k m a L B
  intro h P σ φ Y E S β hφ hY hE
  have hJ := r.tendsto_level.comp hφ.tendsto_atTop
  have hcost := P.slow_shearCost β hJ hY hE hY
  have hall := ((Slow.const hJ (C*D)).mul (hA.comp hφ)).mul
    (Slow.add hJ (hY.pow (m*k)) hcost)
  refine ⟨_,_,hall,Slow.const hJ K,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hheat] with n hn
  refine ⟨hK.le,?_⟩
  intro ε H' t hy hmeas hreg hsub e hε ht g w F hF
  have hbox : ∀ p ∈ S n, p.1 ∈ matBox k m B := fun _ hp ↦ region_fst (hreg hp)
  have hur := (hu (φ n)).2.trans (pow_le_pow_left₀ (side_pos _).le (side_antitone ht) 2)
  have hp := zero_lt_one.trans_le hy
  have hcost' := P.coverCost_nonneg hp.le β (w := 3 ^ P.entries.card) (a := 3 + k * Y n)
    (by positivity) (by positivity)
  have ha := zero_lt_one.trans_le hn.1
  have he := zero_lt_one.trans_le e.one_le
  refine hbands r hu (φ n) (Y n) (side t) H' _ _ _ h (k+1) g w (S n) F
    hy (side_pos _) (side_le_one _) hur ?_ ((r.Q (φ n)).avgBallSup_nonneg t)
    hmeas hF hbox ((r.Q (φ n)).avg_ball_le_avgBallSup t) ?_
  · simp only [Function.comp_apply]
    positivity
  intro l _ γ v hv
  have hmass : (r.Q (φ n)).avg univ ≤ ENNReal.ofReal (M*M) := by
    rw [← Chart.mass_eq]
    exact r.mass_le H.common _
  exact hgrid (r.Q (φ n)) v (u (φ n)) (A (φ n)) _ D (hu.pos _).le hn.1
    (min_le_left _ _) (hscale _ v) hmass (hn.2 v) h P σ (S n) (E n) ε β (Y n) (side t)
    H' hmeas hbox hy hsub e hε hv (side_le_one _) g w l γ

end TraceInduction

end NullSections
