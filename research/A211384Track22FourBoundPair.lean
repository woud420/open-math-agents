import A211384Track22FourBoundFirst

/-!
# A joint sixfold transfer from the smallest and largest deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_pair (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y) (hz : 2*y≤z)
    (hn : 40*z<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b) :
    Q 7 z*Q 7 x≤b^5*Q 6 (13*((z+1)/2)) := by
  let d := (z+1)/2
  let e := (7*z+3)/4
  have hd : z≤2*d ∧ 2*d≤z+1 := by unfold d;omega
  have he : 7*z≤4*e ∧ 4*e≤7*z+3 := by unfold e;omega
  have ha := h.fb_four (by omega : 1<z) (by omega) he.1 (by decide : 0<5) (by decide)
    (by omega) hg
  have hb := h.fb_first hx hy hz (by omega) hc hf hg
  have h₁ := h.scale twoPrime (by omega : 1<d) (by decide : 0<13) (.inr (by decide)) (by omega)
  have h₂ := Nat.mul_le_mul ha (Nat.le_trans hb (Nat.mul_le_mul_left _ h₁))
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ'] at h₂
  have h₃ := tri_overlap (by omega : 0<13*d) (Nat.le_refl _)
    (by omega : 2*(13*d)≤2*(7*z)) (by omega : 7*z≤5*e)
    (by omega : 4*(5*e)≤6*(13*d)) hh
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₃)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_pair
