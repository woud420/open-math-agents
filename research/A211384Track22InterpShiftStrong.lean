import A211384Track22InterpShiftRate

/-!
# The last step at twice the prime is bounded by eight sevenths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem shift_59 : ∀ r : Fin 59, 41≤r.val → r.val%2=1 →
    r.val*Q 2 r.val ≤ (r.val-1)*2*Q 2 (if 4∣r.val-1 then 2*(r.val-1) else 2*(r.val+1)) := by
  decide +kernel

theorem Prior.shift_strong (h : Prior n) (hr : IsPrime r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    59≤r ∧ 24≤Q 2 r ∧ 7*a (2*r)≤8*a (2*r-1) := by
  have hl := h.shift_large hr hn hh
  have ho := odd_prime_not_even hr (by omega)
  have hl' : 59≤r := Nat.le_of_not_lt (fun hu=>Nat.not_le_of_lt (h.shift_half hr (by omega) hn hh)
    (shift_59 ⟨r,hu⟩ hl (by change r%2=1;omega)))
  have hd := Nat.mul_le_mul_right r hl
  have hv := h.shift_half hr (by omega) hn hh
  have ha : 12≤Q 2 (if 4∣r-1 then 2*(r-1) else 2*(r+1)) := by
    split <;> apply h.shift_twelve <;> omega
  have hb := Nat.mul_le_mul_left ((r-1)*2) ha
  have ht : 24≤Q 2 r := by
    apply Nat.le_of_not_lt
    intro hx
    have he := Nat.mul_le_mul_left r (by omega : Q 2 r≤23)
    rw [Nat.mul_comm r 23] at he
    rw [Nat.mul_comm _ 12] at hb
    rw [Nat.mul_comm _ 2] at hb hv
    omega
  have hs := Nat.mul_le_mul_right (a r) ht
  rw [quot] at hs
  have hm := semi_mod twoPrime hr
  rw [show a 2=3 by decide] at hm
  have := step_le (by omega : 3≤2*r)
  exact ⟨hl',ht,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.shift_59
#print axioms A211384Rounding.Prior.shift_strong
