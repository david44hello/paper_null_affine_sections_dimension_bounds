-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.DirectFine
public import NullSections.DirectFineZero
public import NullSections.DirectDirections

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open FlagShear

variable {k m j : ℕ}

/-- An exceptional-direction estimate independent of both maximal
estimates. At codimension one it gives exactly Theorem 1.2. -/
theorem exceptional_direct (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-2*m))) := by
  refine exceptional_of_direct_zero K hK hm hj hjk ?_ b hb hH
  intro P q s θ B M hjq _ hs hθ hθq hgap hB hM hv c
  have hk := hj.trans hjk.le
  have hq := hj.trans hjq
  refine zero_of_direct_fine hk hm hq hjq hs hθ hθq hgap hB hM hv c ?_
  intro z N hN p l hl hκ R W hR hW
  exact direct_fine c hk hm hq hB hN p hl hR hW hκ

/-- Theorem 1.2 for compact K, m ≥ 1, integer 1 ≤ j < k and m+j ≤ b < dimH K,
when m = 1 or dimH K ≥ b+m. No outside estimate. -/
theorem exceptional_exact_range (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal)
    (hr : m = 1 ∨ b + m ≤ (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by
  have he : min (2*b-m-(dimH K).toReal) (b-m-1) =
      min (2*b-m-(dimH K).toReal) (b-2*m) := by
    rcases hr with rfl|hd
    · congr 1
      push_cast
      ring
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [min_eq_left (by linarith),min_eq_left (by linarith)]
  rw [he]
  exact exceptional_direct K hK hm hj hjk b hb hH

end NullSections
