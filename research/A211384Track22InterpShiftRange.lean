import A211384Track22InterpShiftPair

/-!
# An unavoidable doubled quotient loss and its finite exclusion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_half (h : Prior n) (hr : IsPrime r) (hl : 5≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    (r-1)*2*Q 2 (if 4∣r-1 then 2*(r-1) else 2*(r+1))<r*Q 2 r := by
  have he := h.power_tie hr twoPrime hr.large (by
    simpa only [Nat.pow_one] using hr.power_cover r 1) hn hh
  have hv := h.square_low hr twoPrime hl hn he hh
  have ho := odd_prime_not_even hr (by omega)
  have hs : r*r-1=(r-1)*(r+1) := by rw [←Nat.pow_two,←square_split hr.large]
  split
  · exact hv _ ((r+1)/2) (by omega) (by
      rw [hs,←Nat.mul_assoc,show (r+1)/2*2=r+1 by omega,Nat.mul_comm]) (.inr (by omega))
  exact hv _ ((r-1)/2) (by omega) (by
    rw [hs,←Nat.mul_assoc,show (r-1)/2*2=r-1 by omega]) (.inr (by omega))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem shift_range : ∀ r : Fin 41, 5≤r.val → r.val%2=1 →
    r.val*Q 2 r.val ≤ (r.val-1)*2*Q 2 (if 4∣r.val-1 then 2*(r.val-1) else 2*(r.val+1)) := by
  decide +kernel

theorem Prior.shift_large (h : Prior n) (hr : IsPrime r) (hn : 2*(r*r)<n)
    (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) : 41≤r := by
  have := hr.large
  have hl : 5≤r := by
    by_cases ha : r=2
    · subst r
      exact False.elim ((by decide : ¬2*a (2*(2*2)-1)<a (2*(2*2))) hh)
    by_cases hb : r=3
    · subst r
      exact False.elim ((by decide : ¬2*a (2*(3*3)-1)<a (2*(3*3))) hh)
    have := odd_prime_not_even hr (by omega)
    omega
  have := odd_prime_not_even hr (by omega)
  exact Nat.le_of_not_lt (fun hu=>Nat.not_le_of_lt (h.shift_half hr hl hn hh)
    (shift_range ⟨r,hu⟩ hl (by change r%2=1;omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_half
#print axioms A211384Rounding.shift_range
#print axioms A211384Rounding.Prior.shift_large
