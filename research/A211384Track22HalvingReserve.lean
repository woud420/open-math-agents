import A211384Track22HalvingPair

/-!
# The fourfold jump at a pair of large rounded multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.half_exact_top (h : Crossing p q z) (he : G p q z=2*T p q z) :
    Q p z=2*Q p (q*z) ∧ multiplier (p*q*z)=1 := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hj : slots p q z≤1 := by
    apply Nat.le_of_not_lt
    intro hn
    have := h.step_slots (by omega)
    have := h.gpos
    omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    (by omega : 0<z))
  have := h.slots_ge
  have hm' : multiplier (p*q*z)=1 := by omega
  have hj' : slots p q z=1 := by omega
  have h₁ := top_multiplier hp hq hz
  rw [hm',Nat.one_mul] at h₁
  have h₂ : G p q z=2*H p q z := by
    change G p q z=2*(slots p q z*C p q z) at he
    rwa [hj',Nat.one_mul,h₁] at he
  refine ⟨?_,hm'⟩
  rw [←delete_quot hp hq (by omega),Nat.mul_left_comm,←h₂,G,deleted,residual_mul]

theorem Crossing.both_reserve (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (hl : BothLarge p q z) :
    slots p q z*(4*(a (z-1)+2))<multiplier (p*q*z)*a z := by
  obtain ⟨ha,hb,_⟩ := h.ridge_reset (by omega) hs hf
  have hi := h.reserve
  rw [reset_quotient ha,reset_quotient hb,←top_multiplier h.hp h.hq h.hz] at hi
  have hh : T p q z*((test p q z).first (a (z-1)+2)*(test p q z).second
      (a (z-1)+2)*(a (z-1)+2)) < multiplier (p*q*z)*C p q z*(K p z*K q z*a z) := by
    refine Nat.lt_of_lt_of_le ?_ hi
    rcases hs with hs|hs
    · exact ridgeBound.reserve hs hl.1
    rw [Nat.mul_comm ((test p q z).first ..)]
    exact ridgeBound.reserve hs hl.2
  have hh' := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl.1 hl.2))) hh
  change slots p q z*C p q z*_<_ at hh'
  apply Nat.lt_of_mul_lt_mul_left (a:=C p q z*(K p z*K q z))
  rw [show 4=2*2 by decide]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh' (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Crossing.half_exact_top
#print axioms A211384Rounding.Crossing.both_reserve
