import A211384Track21GcdTopDelete

/-!
# A one-sided descent from a maximal base with a small prime divisor

The upper p quotient dominates the p-side modulus after normalization.
Either the loss is exactly two and Q_p is constant from x to q x,
or the multiplier on that side is at least three. In the latter
case only the opposite interior needs to be narrow.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem TopBase.small_side (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (hf : 2*upperG p q (r*x)<factorG p q (r*x) ∨
      mult p x< mult p (q*x) ∨ mult p (q*x)< mult p (q*(r*x)) ∨
      pitch p (r*x)< mult p x) :
    3*M (p*(r*x))≤a (p*(r*x)) := by
  have hz : 3≤r*x := (by decide : 3≤2*2).trans (Nat.mul_le_mul hr.two_le hx)
  have hz₀ : 0<r*x := by omega
  obtain ⟨ha,_,_⟩ := h.small_pitch hr hrq ho hx hs
  obtain ⟨hd,he⟩ := h.small_cofactor hr hrq ho hx
  have h₀ := h.toFirst.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG] at h₀
  have hu := upperG_pos h.hp.pos h.hq.pos hz₀
  have hv := h.hp.pos.trans_le (mult_lower (Nat.mul_pos h.hq.pos hz₀) p)
  have h₁ : 2*pitch p (r*x)< mult p (r*x) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=upperG p q (r*x))
    rw [h₀,←mul_assoc,mul_comm _ 2]
    rcases hf with hf|hf
    · exact (Nat.mul_le_mul_left _ (ha.trans (hd.trans he))).trans_lt
        (Nat.mul_lt_mul_of_pos_right hf hv)
    exact (Nat.mul_lt_mul_of_pos_left (show pitch p (r*x)< mult p (q*(r*x)) by omega)
      (Nat.mul_pos (by decide : 0<2) hu)).trans_le (Nat.mul_le_mul_right _ hb)
  obtain ⟨k,hk⟩ := pitch_dvd h.hp.one_lt hz
  have hk' : 3≤k := by
    rw [hk,mul_comm] at h₁
    exact Nat.lt_of_mul_lt_mul_left h₁
  rw [mult_eq p (r*x),hk,mul_comm (pitch ..),mul_assoc,pitch_eq h.hp.one_lt hz]
  exact Nat.mul_le_mul_right _ hk'

theorem TopBase.small_side_descent (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hz : 26≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (hf : 2*upperG p q (r*x)<factorG p q (r*x) ∨
      mult p x< mult p (q*x) ∨ mult p (q*x)< mult p (q*(r*x)) ∨
      pitch p (r*x)< mult p x)
    (hi : 3*beforeLast p (r*x)≤a (p*(r*x-1))) (hq : narrow q (r*x)) :
    Bad (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hc := Nat.not_prime_of_dvd_of_ne (dvd_mul_right r x) hr.ne_one
    (by simpa using (Nat.mul_lt_mul_of_pos_left hx hr.pos).ne)
  exact h.toFirst.side_descent hz hc hb (h.small_side hr hrq ho hx hs hb hf) hi hq

end A211384Track20
#print axioms A211384Track20.TopBase.small_side
#print axioms A211384Track20.TopBase.small_side_descent
