import A211384Track20FirstCrossHigh
import A211384Track20FirstCrossHighCap

/-!
# A square upper bound on every first binary crossing with base through 2500000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

set_option exponentiation.threshold 5000 in
theorem TopBase.high_square (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hz : z≤2500000) : d<z^2 := by
  rcases le_or_gt z 851234 with hh|hh
  · exact h.binary_square hc hh
  by_contra! hd
  obtain ⟨i,r,hr,_,he,hb,_⟩ := h.binary_shape hc hd
  have h₀ := Nat.pow_le_pow_left hh.le 2
  have hv : 2*(d/2)=d := by rw [pow_succ',mul_assoc] at he;omega
  have h₁ := hc.big_triple hv (by omega)
  have h₂ := (hc.ratio hr he).2.2
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left (binary_high_cap h.hz.le hz) 2)
    (binary_high_cap (show 1≤2^i from pow_pos (by decide : 0<(2:ℕ)) i) (by omega))
  exact (by decide +kernel : ¬((2:ℕ)^3568 < (2^1000)^2*2^1000))
    (h₁.trans (h₂.trans_le h₃))

theorem First.binary_full (h : First 2 q z) :
    ∃ r t, TopBase 2 r t ∧ 2*r*t=2*q*z ∧ z≤t ∧ 8645≤t ∧
      (2500000<t ∨ ∃ d, CrossLast 2 r t 1 d ∧ d<t^2) := by
  obtain ⟨r,t,ht,he,hz,_⟩ := h.top_base
  refine ⟨r,t,ht,he,hz,ht.binary_start,?_⟩
  rcases lt_or_ge 2500000 t with hh|hh
  · exact .inl hh
  obtain ⟨d,hd⟩ := ht.toFirst.cross_last (by decide : 0<1) ht.hq.one_lt (.inr (by decide))
  exact .inr ⟨d,hd,ht.high_square hd hh⟩

end A211384Track20
#print axioms A211384Track20.TopBase.high_square
#print axioms A211384Track20.First.binary_full
