import A211384Track22FixLane

/-!
# A dyadic packing with bounded integer rounding cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_dyadic_pack (h : Prior n) (hr : 1<r) (hx : 5*(2^k*r)≤x)
    (ht : 1000*x≤t) (hy : 9*t≤y) (hu : 2^k*(y+8*p)≤2*(p*t))
    (hn : 2*(p*t)<n) (hc : Q 2 x≤b) (hf : Q 2 t≤b) :
    ∃ w, y≤w ∧ w+8*p≤2^k*(y+8*p) ∧ Q (2^k) (2*r)^2*a y≤b^(2*k)*a w := by
  induction k with
  | zero =>
    refine ⟨y,Nat.le_refl _,by omega,?_⟩
    rw [Nat.pow_zero,Q,Nat.one_mul,Nat.div_self (positive (by omega : 0<2*r))]
    simp
  | succ k ih =>
    have hr' := Nat.le_mul_of_pos_left r (Nat.pow_pos (by decide : 0<2) (n:=k))
    rw [Nat.pow_succ',Nat.mul_assoc] at hx hu ⊢
    obtain ⟨v,hv,hh,hi⟩ := ih (by omega) (by omega)
    obtain ⟨w,hw,h₁,h₂⟩ := h.fix_lane_step (by omega : 1<2*(2^k*r)) (by omega) ht
      (by omega : 9*t≤v) (by omega) hn hc hf
    refine ⟨w,by omega,by omega,?_⟩
    rw [q_mul (Nat.pow_pos (by decide)) (by omega : 0<2*r),
      Nat.mul_left_comm (2^k) 2,Nat.mul_pow,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    rw [Nat.mul_left_comm (Q 2 _ ^2)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
    rw [←Nat.mul_assoc,←Nat.pow_add,show 2*(k+1)=2*k+2 by omega]
    exact Nat.le_refl _

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_dyadic_pack
