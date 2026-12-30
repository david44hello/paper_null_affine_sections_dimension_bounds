-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SingularFine

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
namespace FlagShear
variable {k m q j : ℕ} {P : Chart k m} {B s θ z M R : ℝ}

theorem Component.parameters (a : Component P q B θ) (z : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ (1+lam) * a.θ₀ ≤ θ ∧
      ∃ N : ℕ, 1 ≤ N ∧ z-θ ≤ 2*(N:ℝ)*lam := by
  let lam := (θ - a.θ₀) / a.θ₀
  have h₀ := a.pos
  have hp : 0 < lam := div_pos (sub_pos.mpr a.gap) h₀
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((z-θ)/(2*lam)))
  obtain ⟨hN₀,hN'⟩ := max_lt_iff.mp hN
  refine ⟨lam,hp,?_,N,by exact_mod_cast hN₀,?_⟩
  · rw [add_mul,one_mul,show lam * a.θ₀ = θ - a.θ₀ from div_mul_cancel₀ _ h₀.ne']
    exact le_of_eq (by ring)
  · linarith [(div_lt_iff₀ (by positivity : 0 < 2*lam)).mp hN']

def Component.rebase (c : Component P q B θ) {Q : Chart k m}
    (h : Q.ξ = P.ξ) : Plan Q.ξ q where
  law := c.plan.law
  finite := c.plan.finite
  marginal := c.plan.marginal.trans h.symm

open Plan

def FineOn (c : Component P q B θ) (j : ℕ) (s M R K : ℝ) (l : ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Chart k m) (e : Q.ξ = P.ξ) (H : ℝ) (J n : ℕ),
    Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R → Q.mass ≤ ENNReal.ofReal (M*M) →
    1 ≤ H → 1 ≤ n → Profile Q q (B+q) s K J →
    (∫⁻ w, ENNReal.ofReal (bandSize (output Q H (fullEnv Q q l) w.1) n)
      ∂samples Q (c.rebase e)) ≤ ENNReal.ofReal (C * (H * side n ^ κ))

def UniformModels (_c : Component P q B θ) (j : ℕ) (M R K : ℝ)
    (l : ℕ) (p : DeepParams m q s z θ) : Prop :=
  ∃ V : ℝ, 0 ≤ V ∧ gainFactor (m+q) l * K ≤ V ∧
    ∀ (Q : Chart k m) (J : ℕ), Q.ξ = P.ξ →
      Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R → Q.ξ univ ≤ ENNReal.ofReal M →
      Q.mass ≤ ENNReal.ofReal (M*M) → Profile Q q (B+q) s K (p.L*J) → 1 ≤ p.G*J →
      ∃ F : Resolution Q q, BandBounds F p M V J (recordSquare Q q s K l (p.L*J))

theorem fixed_construction (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B)
    (c : Component P q B θ) (hc : Common (singleChart P) j s B M)
    (p : DeepParams m q s z θ) (l : ℕ) (hl : (z-(m+(q:ℝ)))/2 < l)
    (hmodels : ∀ R K : ℝ, 1 ≤ R → 0 ≤ K → UniformModels c j M R K l p) :
    BandConstruction (singleChart P) M p := by
  have hp : P.Valid j s B M := hc.valid 0 _ rfl
  obtain ⟨R,hR,hsub⟩ := hp.compact.isBounded.subset_closedBall_lt 1 0
  have hD : 0 < B+(q:ℝ) := by positivity
  obtain ⟨A,hA,hprof⟩ := profile_bound hk (show 1 ≤ m+q by omega) hD
  let N := M*M + 1
  let K := A * R ^ (k+m) * N
  have hN : 1 ≤ N := le_add_of_nonneg_left (mul_self_nonneg _)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (zero_le_one.trans hA)
    (pow_nonneg (zero_le_one.trans hR.le) _)) (zero_le_one.trans hN)
  obtain ⟨V,hV,hg,hmodel⟩ := hmodels R K hR.le hK
  intro r
  let w i := recordSquare (r.Q i) q s K l (p.L * r.level i)
  refine ⟨l,fun _ ↦ V,w,hl,Slow.const r.tendsto_level V,?_,?_⟩
  · exact Eventually.of_forall fun i n _ ↦ by
      unfold w
      rw [recordSquare_root _ _ _ hK,abs_of_nonneg hV]
      exact mul_le_mul_of_nonneg_right hg (tsum_nonneg (capTerm_nonneg _ _ _ _ _ _))
  filter_upwards [r.tendsto_level.eventually (eventually_ge_atTop 1)] with i hi
  have he : r.P i = P := r.admissible i
  have hk' : (r.Q i).K ⊆ Metric.closedBall 0 R := by
    change (r.P i).K ⊆ _
    rwa [he]
  have hξ : (r.Q i).ξ = P.ξ := by
    change (r.P i).ξ = _
    rw [he]
  have hv := r.valid hc i
  rw [abs_of_nonneg hV]
  refine hmodel _ _ hξ hv hk' ((r.cut_common hc).law i _ rfl) (r.mass_le hc i) ?_
    (Nat.mul_pos (by linarith [p.two_lt_G]) hi)
  have hμ := r.mass_le hc i
  rw [Chart.mass_eq] at hμ
  have hle : M*M ≤ N := le_add_of_nonneg_right zero_le_one
  refine hprof _ N R s _ hN hR.le (hμ.trans (ENNReal.ofReal_le_ofReal hle)) ?_ ?_
  · intro t ht ht1 x
    exact (r.avg_growth hc i t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hle (by positivity)))
  exact nonpos_iff_eq_zero.mp ((measure_mono (compl_subset_compl.mpr hk')).trans hv.avg_on_K.le)

end FlagShear

end NullSections
