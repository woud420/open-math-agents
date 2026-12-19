import A211384Track22FixSquare

/-!
# Separated primes in the thirteen case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_thirteen_away (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : 3*q≤r)
    (hn : 2*(13*(q*r))<n) (hc : Q 2 (13*(q*r))≤b)
    (hm : a (13*(q*r))≤b*modulus (13*(q*r))) :
    a (26*r)≤b^8*a (12*r) := by
  obtain ⟨h₁,h₂,_,h₄⟩ := odd_grid_low h thirteenPrime hq hr (by decide) (by omega) (by omega) hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hj := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hs := (h.fix_thirteen_balance hq hr hh (by omega) hn hc hm).1
  obtain ⟨k,hk,hu,hv⟩ := ceil_mul (by omega : 0<2*q) (by omega : 0<r)
  have ht := h.row (by decide : 0<7) hk (by omega : 1<2*q) (.inl (by decide)) (by omega)
  have hu' := Nat.mul_le_mul_right (a q) h₁
  rw [quot] at hu'
  have hv' := Nat.mul_le_mul ht hu'
  rw [quot,Nat.mul_left_comm _ b,←Nat.mul_assoc _ (Q 7 (k*(2*q)))] at hv'
  have hw : Q 13 q≤b*Q 7 (k*(2*q)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot]
    exact Nat.le_trans (term_mono (by omega)) hv'
  have hd := Nat.le_trans hs (Nat.mul_le_mul_left _ hw)
  have hg := Nat.mul_le_mul_left (Q 7 (k*(2*q))) (term_mono hu)
  rw [quot] at hg
  have hh' := Nat.mul_le_mul_right (a r) hd
  rw [quot,Nat.mul_assoc,Nat.mul_assoc] at hh'
  have h₅ := Nat.mul_le_mul_right (a (13*r)) h₄
  rw [quot,show 2*(13*r)=26*r by omega] at h₅
  have h₆ := Nat.le_trans hh' (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans hg (term_mono (by omega : 7*(k*(2*q))≤12*r)))))
  exact Nat.le_trans h₅ (Nat.le_trans (Nat.mul_le_mul_left b h₆)
    (Nat.le_of_eq (by rw [Nat.pow_succ b 7,Nat.pow_succ b 6];ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_thirteen_away
