import A211384Track22InterpPackThirtySeven
import A211384Track22SpanPrime

/-!
# The prime predecessor forces a large quotient at the odd base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_prime_cost (hq : IsPrime q) (hl : 3≤q) (hz : 1<z) (ht : z≤q)
    (hd : Q 2 q<u) (hw : u*interior q z<a (2*q)) :
    a q<u*Q z (q-1) ∧ a q<u*Q z q := by
  have hp := positive (by omega : 0<q)
  have he := prime_step hq hl
  have hh : q*(z-1)≤z*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm q z]
    omega
  have hi : z*(q-1)≤q*z-1 := by
    have := Nat.le_mul_of_pos_right z (by omega : 0<q)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q z]
    omega
  have hm : Q (z-1) q<Q z (q-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    have hh' := term_mono hh
    have := q_pos (by omega : 0<z) (by omega : 0<q-1)
    rw [quot,Nat.mul_comm (z-1),he,Nat.mul_succ,quot]
    omega
  have ha : a q<u*Q z (q-1) := by
    have hn := Nat.mul_le_mul_right (a q) (show Q (z-1) q+1≤Q z (q-1) from hm)
    rw [Nat.succ_mul,quot,Nat.mul_comm (z-1)] at hn
    have hh' : Q z (q-1)*a q=a (z*(q-1))+Q z (q-1) := by
      rw [he,Nat.mul_succ,quot]
    have hk := term_mono hi
    have hc : a q≤interior q z+Q z (q-1) := by
      rw [interior]
      omega
    have hu := Nat.mul_le_mul_left u hc
    rw [Nat.mul_add] at hu
    have hv := Nat.mul_le_mul_right (a q) (show Q 2 q+1≤u from hd)
    rw [Nat.succ_mul,quot] at hv
    omega
  refine ⟨ha,?_⟩
  by_cases hb : Q z (q-1)≤a q
  · exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _
      (unit_carry (by omega) (by omega) he hb (Nat.le_refl _)))
  have hk := unit_carry (by omega) (by omega) he (Nat.le_refl _) (by omega : a q≤Q z (q-1))
  have := q_pos (by decide : 0<2) (by omega : 0<q)
  exact Nat.lt_of_le_of_lt hk (lt_index (by omega) (by omega))

theorem Peak.pack_prime_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (ht : z≤q) (ho : ¬2∣z) :
    a q<Q 2 z*Q z (q-1) ∧ a q<Q 2 z*Q z q := by
  have hc : ¬IsPrime z := by
    intro hh
    have := h.step_strict (by omega) hb hs hf
    have := prime_step hh (by omega)
    have := positive (by omega : 0<z-1)
    omega
  have hl := h.prime_low hc (.inr ho) (h.step_resets (by omega) hb hs hf).2.2
  exact A211384Rounding.pack_prime_cost h.pair.right (by omega) (by omega) ht hl
    ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2

end A211384Rounding
#print axioms A211384Rounding.pack_prime_cost
#print axioms A211384Rounding.Peak.pack_prime_cost
