import A211384Track22InterpShiftWitness

/-!
# The reflected comparison and a small final semiprime step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.binary_left (h : Prior n) (hr : IsPrime r) (hl : 5≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    2*a (r*r-4)*a (2*r-4)<a (r*r)*a (2*r) := by
  have he := h.power_tie hr twoPrime hr.large (by
    simpa only [Nat.pow_one] using hr.power_cover r 1) hn hh
  have ho := odd_prime_not_even hr (by omega)
  obtain ⟨h₁,h₂⟩ := shift_factor (by decide : 0<2) (by omega : 2<r) (by decide : 0<1)
  simp only [Nat.mul_one,Nat.mul_comm (r-2) (r+2)] at h₁ h₂
  have ha := h.scale twoPrime (by omega : 1<r-2) (by omega : 0<r+2) (.inr (by omega)) (by omega)
  have hb := Nat.mul_le_mul_right (a ((r+2)*(r-2))) ha
  rw [quot,h₁] at hb
  have hc := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_trans hb (term_mono (by omega : 2*(r*r-4)≤2*(r*r)-1)))) hh
  rw [←quot 2 (r*r),he,Nat.mul_comm (Q 2 (r-2)),←Nat.mul_assoc,Nat.mul_comm (Q 2 r)] at hc
  have hd := Nat.mul_lt_mul_of_pos_right hc (positive (by omega : 0<r-2))
  rw [Nat.mul_assoc,quot,Nat.mul_assoc (a (r*r)),show 2*(r-2)=2*r-4 by omega] at hd
  exact Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : r-2≤r)))
      (Nat.le_of_eq (quot ..))))

theorem Prior.binary_price (h : Prior n) (hr : IsPrime r) (hl : 41≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    12≤Q 2 r ∧ 3*a (2*r)≤4*a (2*r-1) := by
  have hr' := Nat.mul_le_mul_right r hl
  have he := h.power_tie hr twoPrime hr.large (by
    simpa only [Nat.pow_one] using hr.power_cover r 1) hn hh
  have hv := h.square_low hr twoPrime (by omega) hn he hh
    (r*r-1) 1 (by omega) (by rw [Nat.one_mul]) (.inr (by decide))
  have ht := h.step_six (by omega : 23≤r*r-1) (by omega)
  have hk : 12≤Q 2 r := by
    apply Nat.le_of_not_lt
    intro hc
    have ha := Nat.mul_le_mul_left r (by omega : Q 2 r≤11)
    have hb := Nat.mul_le_mul_left ((r-1)*2) ht
    rw [Nat.mul_comm r 11] at ha
    rw [Nat.mul_comm _ 6] at hb
    rw [Nat.mul_comm _ 2] at hb hv
    omega
  have ha := Nat.mul_le_mul_right (a r) hk
  rw [quot] at ha
  have hm := semi_mod twoPrime hr
  rw [show a 2=3 by decide] at hm
  have := step_le (by omega : 3≤2*r)
  exact ⟨hk,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.binary_left
#print axioms A211384Rounding.Prior.binary_price
