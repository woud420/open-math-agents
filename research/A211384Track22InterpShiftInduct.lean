import A211384Track22InterpShiftShort

/-!
# Composite witnesses for all doubled powers at primes from eleven onward
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_sum_cap (hl : 11≤r) (j : Nat) :
    4*(2*shift_sum r 2 j)+1≤r^(j+1) := by
  induction j with
  | zero => rw [shift_sum,Nat.pow_one];omega
  | succ j ih =>
    have hv := Nat.mul_le_mul_right (r^(j+1)) hl
    rw [shift_sum,Nat.pow_succ' (m:=r) (n:=j+1)]
    omega

theorem shift_pow_cap (hl : 11≤r) (j : Nat) :
    5*2^(j+1)≤r^(j+1) := by
  induction j with
  | zero => rw [Nat.pow_one,Nat.pow_one];omega
  | succ j ih =>
    have hv := Nat.mul_le_mul_right (r^(j+1)) hl
    rw [Nat.pow_succ',Nat.pow_succ' (m:=r)]
    omega

theorem shift_two_short (hr : IsPrime r) (hl : 11≤r) (hx : 1<x) (hc : cover r r x)
    (hk : 0<k) (hw : 4*k+1≤r*x-1-k) (hj : 0<j) (hu : 4*j+1≤x)
    (hh : 2*a (r*x-1-k)*a x<a (r*x)*a (x+j)) :
    ShiftSmall x j ∨ ShiftSmall (r*x-1-k) k := by
  have h₁ := Nat.mul_le_mul_right x hl
  have h₂ := quotient_spacing (by omega : 0<x) (by decide : 0<1) (by decide : 1≤10)
  have h₃ := q_pos (by decide : 0<1) (by omega : 0<x)
  have h₄ := Nat.mul_le_mul_right (a x) (by omega : 10≤Q 10 x)
  rw [quot] at h₄
  have h₅ := term_mono (by omega : 10*x≤r*x-1)
  have h₆ := power_margin hr hx hc
  apply Classical.byContradiction
  intro hn
  have hv := shift_moderate hk hw (fun ht=>hn (.inr ht))
  rw [Nat.sub_add_cancel (by omega : k≤r*x-1)] at hv
  have ha : 30*a (r*x)≤44*a (r*x-1-k) := by omega
  have hb := shift_moderate hj hu (fun ht=>hn (.inl ht))
  have ht := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm 30,Nat.mul_mul_mul_comm 44] at ht
  rw [Nat.mul_assoc 2] at hh
  omega

theorem Prior.shift_power_pair (h : Prior n) (hr : IsPrime r) (hl : 11≤r)
    (hn : 2*r^(j+2)<n) (hh : 2*a (2*r^(j+2)-1)<a (2*r^(j+2))) :
    ShiftSmall (r^(j+1)) (2*shift_sum r 2 j) ∨
    ShiftSmall (r^(j+2)-2^(j+2)) (2^(j+2)-1) := by
  have hx := Nat.one_lt_pow (by omega : j+1≠0) hr.large
  have ho := odd_prime_not_even hr (by omega)
  have hv := (h.geometric_shift (j:=j) hr twoPrime (by decide : 0<2) (by omega)
    (.inr (by omega)) hn hh).2
  have hu := shift_sum_cap hl j
  have ha : 5*2^(j+2)≤r^(j+2) := shift_pow_cap hl (j+1)
  have hb := Nat.one_lt_pow (by omega : j+2≠0) (by decide : 1<2)
  have hc := shift_sum_pos (by omega : 0<r) 2 j
  rw [show r^(j+2)=r*(r^(j+1)) from Nat.pow_succ' ..] at hv ha ⊢
  rw [show r*(r^(j+1))-2^(j+2)=r*(r^(j+1))-1-(2^(j+2)-1) by omega] at hv ⊢
  rw [shift_sum] at hv
  exact shift_two_short hr hl hx (hr.power_cover r (j+1)) (by omega) (by omega)
    (by omega) hu hv

end A211384Rounding
#print axioms A211384Rounding.shift_sum_cap
#print axioms A211384Rounding.shift_pow_cap
#print axioms A211384Rounding.shift_two_short
#print axioms A211384Rounding.Prior.shift_power_pair
