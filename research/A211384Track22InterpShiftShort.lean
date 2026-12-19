import A211384Track22InterpShiftGrow

/-!
# A composite witness in one of two short intervals below a doubled prime cube
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ShiftSmall (x j : Nat) : Prop :=
  ∃ i, x<i ∧ i≤x+j ∧ ¬IsPrime i ∧ multiplier i≤4*j ∧ (4*j+1)*a (i-1)<(4*j)*a i

theorem shift_short (hj : 0<j) (hx : 4*j+1≤x) (hh : 7*a x<5*a (x+j)) : ShiftSmall x j := by
  apply Classical.byContradiction
  intro hn
  have := shift_moderate hj hx hn
  omega

theorem shift_upper (hr : IsPrime r) (hl : 25≤r) (hx : 1<x) (hc : cover r r x)
    (hk : 0<k) (hw : 4*k+1≤r*x-1-k) (hh : 7*a (r*x-1-k)<5*a (r*x)) :
    ShiftSmall (r*x-1-k) k := by
  have h₁ := Nat.mul_le_mul_right x hl
  have h₂ := quotient_spacing (by omega : 0<x) (by decide : 0<1) (by decide : 1≤24)
  have h₃ := q_pos (by decide : 0<1) (by omega : 0<x)
  have h₄ := Nat.mul_le_mul_right (a x) (by omega : 24≤Q 24 x)
  rw [quot] at h₄
  have h₅ := term_mono (by omega : 24*x≤r*x-1)
  have h₆ := power_margin hr hx hc
  apply Classical.byContradiction
  intro hn
  have hv := shift_moderate hk hw hn
  rw [Nat.sub_add_cancel (by omega : k≤r*x-1)] at hv
  omega

theorem Prior.shift_cube_pair (h : Prior n) (hr : IsPrime r) (hl : 25≤r)
    (hn : 2*r^3<n) (hh : 2*a (2*r^3-1)<a (2*r^3)) :
    ShiftSmall (r*r) (2*r+4) ∨ ShiftSmall (r^3-8) 7 := by
  have h₀ := Nat.mul_le_mul_right r hl
  have h₁ := Nat.mul_le_mul_right (r*r) hl
  have h₂ := odd_prime_not_even hr (by omega)
  have ha := (h.geometric_shift (j:=1) hr twoPrime (by decide : 0<2) (by omega)
    (.inr (by omega)) hn hh).2
  change 2*a (r^3-8)*a (r^2)<a (r^3)*a (shift_sum r 2 2) at ha
  have he : shift_sum r 2 2=r*r+(2*r+4) := by
    change r^2+2*(r^1+2*1)=_
    rw [Nat.pow_one,Nat.pow_two,Nat.mul_add,Nat.mul_one]
  rw [he,Nat.pow_two] at ha
  rcases shift_rise ha with hs|hs
  · exact .inl (shift_short (by omega) (by omega) hs)
  have hc : cover r r (r*r) := by simpa only [Nat.pow_two] using hr.power_cover r 2
  rw [show r^3=r*(r*r) by rw [Nat.pow_succ',Nat.pow_two],
    show r*(r*r)-8=r*(r*r)-1-7 by omega] at hs ⊢
  exact .inr (shift_upper hr hl (by omega) hc (by decide : 0<7) (by omega) hs)

end A211384Rounding
#print axioms A211384Rounding.shift_short
#print axioms A211384Rounding.shift_upper
#print axioms A211384Rounding.Prior.shift_cube_pair
