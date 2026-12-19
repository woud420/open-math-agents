import A211384Track22InterpExtraRoutes

/-!
# Folding the smaller factor into its own square
-/
namespace A211384Rounding

variable {r s d k b m x n u v i : Nat}

theorem ExtraFold.sq (he : ExtraFold r s) (h : Prior n) (hx : 1<x)
    (hr : 0<r) (hs : r<s) (ho : ¬2∣r)
    (hn : r*(s*x)≤n) : ExtraSquare r s x := by
  obtain ⟨i,u,v,k,b,hi,hu,hv,hk,hb,ho',ho'',h₁,h₂,h₃,h₄,h₅,h₆⟩ := he
  have ha := h.product hr hr hx (.inl ho) (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hs (by omega)) hr) hn)
  unfold ExtraSquare
  rw [←Nat.mul_assoc] at hn ⊢
  rw [←Nat.mul_assoc r] at ha
  have hh := h.interp_extra_fold hx hu hv hi ho' h₁ h₂ h₅ hn
  have hg := h.interp_extra_fold hx hk hb (by decide) ho'' h₃ h₄ h₆ hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) (positive (by omega : 0<x)))
  rw [←Nat.mul_pow,Nat.mul_right_comm,quot,Nat.pow_two (a x),
    ←Nat.mul_assoc _ (a x),Nat.mul_assoc _ (Q 2 x),quot]
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<x)))
  rw [Nat.pow_two,Nat.pow_two]
  have hv' := Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.le_refl (a (s*x))))
    (Nat.le_refl (a (i*x)*a (s*x)))
  have hw' := Nat.mul_le_mul (Nat.mul_le_mul hh (Nat.le_refl (a x))) hg
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv'
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hw' (Nat.le_of_eq (by ac_rfl)))))

theorem interp_extra_straight (hr : 0<r) (hs : 0<s)
    (h₁ : 2*((r+2)*(s+5)+12)≤r*s*3)
    (h₂ : 3*((r+3)*(s+7)+8)≤r*s*4) : ExtraStraight r s := by
  exact ⟨3,2,by decide,by decide,
    interp_extra_fit hr hs (by decide) (by decide) (by decide) h₁,
    interp_extra_fit hr hs (by decide) (by decide) (by decide) h₂⟩

theorem interp_extra_large (hr : 32≤r) (hs : r+2≤s) : ExtraStraight r s := by
  have hh := Nat.mul_le_mul (show 23≤r-9 by omega) (show 13≤s-21 by omega)
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_comm r 21] at hh
  have hu := Nat.mul_le_mul_left r (show 21≤s by omega)
  rw [Nat.mul_comm r 21] at hu
  apply interp_extra_straight (by omega) (by omega)
  · rw [Nat.add_mul r,Nat.mul_add r,Nat.mul_comm r 5]
    omega
  rw [Nat.add_mul r,Nat.mul_add r,Nat.mul_comm r 7]
  omega

end A211384Rounding
#print axioms A211384Rounding.ExtraFold.sq
#print axioms A211384Rounding.interp_extra_straight
#print axioms A211384Rounding.interp_extra_large
