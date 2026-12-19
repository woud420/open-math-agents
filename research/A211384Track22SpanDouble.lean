import A211384Track22SpanMargin

/-!
# The successor of a repeated prime must more than double
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.square_double (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 24≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    2*a r<a (r+1) := by
  have ht := Nat.mul_le_mul_right r hl
  have hm := h.square_predecessor hr hl (Nat.lt_trans (lt_index hs.large (by omega)) hn)
  have hw := step_le (by omega : 3≤r*r)
  have hc : cover r r r := by simpa only [Nat.pow_one] using hr.power_cover r 1
  rw [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at hw
  have hy := positive (by omega : 0<r*r-1)
  have hv := h.square_transfer_bound hr hs (by omega) ho hn hy
    (Nat.le_trans (Nat.mul_le_mul_left _ hw) (Nat.le_of_eq (Nat.mul_comm ..))) he hh
  rw [Nat.mul_comm _ 2] at hv
  have ha := square_shortfall hm hv
  apply Nat.lt_of_le_of_ne ha
  intro h₀
  have h₁ := step_three_dvd (by omega : 3≤r+1) (by rw [Nat.add_sub_cancel];exact h₀.symm)
  rw [Nat.add_sub_cancel] at h₁
  exact step_prime_term hr (by omega) h₁


theorem Prior.square_small (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) : 24≤r := by
  have ht := hs.large
  have hl := hr.large
  apply Nat.le_of_not_lt
  intro hu
  by_cases hi : r=2
  · subst r
    have h₁ := term_mono (by omega : t*2≤t*(2*2)-1)
    rw [←quot t (2*2),he,show a (2*2)=6 by decide] at hh
    rw [←quot t 2,show a 2=3 by decide] at h₁
    omega
  by_cases hi' : r=3
  · subst r
    have hv := h.product (by decide : 0<2) (by omega : 0<t) (by decide : 1<4)
      (.inr (odd_prime_not_even hs (by omega))) (by omega)
    have ha := term_mono (by omega : t*3≤t*4)
    have hb := term_mono (by omega : 2*(t*4)≤t*(3*3)-1)
    rw [←quot t 3,show a 3=4 by decide] at ha
    rw [←quot t (3*3),he,show a (3*3)=20 by decide] at hh
    rw [show a (2*4)=18 by decide,show a 4=6 by decide] at hv
    omega
  have hl' : 5≤r := by
    have := odd_prime_not_even hr (by omega)
    omega
  have hc : r≠5 := by
    intro hh'
    subst r
    exact h.square_semi hr hs (by decide) ho hn he hh twoPrime threePrime rfl
  have hv := h.square_next hr hs hl' ho hn he hh
  have h₁ : ∀ i : Fin 24, 7≤i.val → i.val%2=1 →
      i.val*a (i.val+1)≤(i.val-1)*2*a i.val := by decide +kernel
  have := odd_prime_not_even hr (by omega)
  exact Nat.not_le_of_lt hv (h₁ ⟨r,hu⟩ (by change 7≤r;omega) (by change r%2=1;omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.square_double
#print axioms A211384Rounding.Prior.square_small
