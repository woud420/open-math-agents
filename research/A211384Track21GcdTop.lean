import A211384Track21RatioSkip
import A211384Track21TripleLarge

/-!
# A side modulus below the final quotient of a maximal base

Let z=r x, where r<q and z has no prime divisors except p and r.
The final quotient controls Q_p(q x), and hence Q_p(x).
After division by a(z), the modulus at p z divides Q_p(x).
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

theorem TopBase.small_cofactor (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) :
    mult p x≤ mult p (q*x) ∧ mult p (q*x)≤ mult p (q*(r*x)) := by
  have hr' : x<r*x := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (show 0<x by omega)
  exact ⟨mono_product h.prior h.hp.pos hx h.hq.pos h.toFirst.odd
    (Nat.mul_lt_mul_of_pos_left hr' (Nat.mul_pos h.hp.pos h.hq.pos)),
    h.after (Nat.mul_lt_mul_of_pos_right hrq (by omega : 0<x)) (mul_left_comm ..) ho⟩

theorem TopBase.small_pitch (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r) :
    pitch p (r*x)≤ mult p x ∧ mult p x≤ mult p (q*(r*x)) ∧
      a (p*(r*x))≠M (p*(r*x)) := by
  have hz : 3≤r*x := (by decide : 3≤2*2).trans (Nat.mul_le_mul hr.two_le hx)
  have hd := pitch_single h.hp hr hz hs
  have hl := Nat.le_of_dvd (h.hp.pos.trans_le (mult_lower (by omega : 0<x) p)) hd
  obtain ⟨ha,hb⟩ := h.small_cofactor hr hrq ho hx
  refine ⟨hl,ha.trans hb,?_⟩
  have hh := (hl.trans (ha.trans hb)).trans_lt h.hd
  have ht := Nat.mul_lt_mul_of_pos_right hh (pos (r*x) (by omega))
  rw [pitch_eq h.hp.one_lt hz,←mult_eq] at ht
  exact ht.ne'

theorem TopBase.small_pitch_descent (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hz : 26≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (hd : d∣M (p*(r*x))) (he : d∣a (p*(r*x-1))) (hi : beforeLast p (r*x)<d)
    (hq : narrow q (r*x)) :
    Bad (r*x) ∧ Earlier (p*q*(r*x)) := by
  have hc := Nat.not_prime_of_dvd_of_ne (dvd_mul_right r x) hr.ne_one
    (by simpa using (Nat.mul_lt_mul_of_pos_left hx hr.pos).ne)
  exact h.toFirst.skip_descent hz hc hb (h.small_pitch hr hrq ho hx hs).2.2 hd he hi hq

end A211384Track20
#print axioms A211384Track20.TopBase.small_cofactor
#print axioms A211384Track20.TopBase.small_pitch
#print axioms A211384Track20.TopBase.small_pitch_descent
