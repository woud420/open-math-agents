import A211384Track22OffsetLNineLast

/-!
# Using the additional third before the final doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_nine_middle (h : Prior n) (hy : 10000≤y) (hz : 2*y+100≤z)
    (ht : 114*z≤t) (hn : 2*t<n)
    (hf : Q 2 y≤b) (hi : Q 2 (19*z)≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) :
    Q 19 y≤b^4*Q 3 ((t+2)/3) := by
  have ha := h.off_nine_seven hy (by omega : 2*(19*y)+100≤19*z) (by omega) hf hi
  let d := (19*z+6)/7
  have hd : 19*z≤7*d ∧ 7*d≤19*z+6 := by unfold d;omega
  let e := (t+14)/15
  have he : t≤15*e ∧ 15*e≤t+14 := by unfold e;omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<d) (by omega : 0<e)
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<7) hk (.inl (by decide))
    h₁ (by omega) (by omega : (t-1)/3≤5*e) (by omega) hu
  have hc := h.fo_compress (by omega : 1<e) (by decide : 0<5) (by decide : 0<5) (.inl (by decide))
    (by omega : (t+2)/3≤5*e) (by omega) (by omega : t≤3*((t+2)/3)) hn hj
  rw [show 4=2+(1+1:Nat) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_one,
    Nat.mul_assoc (b^2),Nat.mul_assoc b]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hc)))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_nine_middle
