import A211384Track22SpanExact

/-!
# A repeated prime forces an almost twofold jump at its successor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.square_next (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    (r-1)*2*a r<r*a (r+1) := by
  have hv := h.square_transfer_bound hr hs hl ho hn (by omega : 0<r-1)
    (square_control hr hl (by omega) (by omega)) he hh
  rwa [Nat.sub_add_cancel (by omega : 1≤r)] at hv

theorem next_small (hr : IsPrime r) (hl : 5≤r) (hu : r<11)
    (hv : 8*a r<5*a (r+1)) : r=5 := by
  have h₀ : r≠6 ∧ r≠8 ∧ r≠10 := by
    have := odd_prime_not_even hr (by omega)
    omega
  have h₁ : r≠9 := by
    intro he
    subst r
    rcases hr.factors 3 (by decide) with h|h <;> omega
  by_cases h₂ : r=7
  · subst r
    exact False.elim ((by decide : ¬8*a 7<5*a (7+1)) hv)
  omega

theorem Prior.square_semi (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (ho : t≠2) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r)))
    (hp : IsPrime p) (hq : IsPrime q) (hd : r+1=p*q) : False := by
  have hv := h.square_next hr hs hl ho hn he hh
  have h₁ := Nat.mul_le_mul_right r hl
  have h₂ := lt_index hs.large (by omega : 0<r*r)
  have h₃ := h.step_semi hp hq (by omega)
  rw [←hd,Nat.add_sub_cancel] at h₃
  by_cases hu : r<11
  · have h₄ := next_small hr hl hu (h.square_neighbor_jump hr hs hl ho hn he hh)
    subst r
    have hw := h.square_transfer_bound hr hs (by decide) ho hn (by decide : 0<10)
      (by decide +kernel : 10*a (5*5)≤11*a (5*5-1)) he hh
    exact (by decide +kernel : ¬10*2*a 5<11*a (5+1)) hw
  have h₄ := Nat.mul_le_mul_left r h₃
  have h₅ := Nat.mul_le_mul_right (a r) (by omega : r*9≤5*((r-1)*2))
  rw [Nat.mul_left_comm r 5,←Nat.mul_assoc r 9] at h₄
  rw [Nat.mul_assoc 5] at h₅
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.square_next
#print axioms A211384Rounding.next_small
#print axioms A211384Rounding.Prior.square_semi
