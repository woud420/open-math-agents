import A211384Track22FourBoundMixedPrefix

/-!
# Placing a squared prefix and the middle deletion at the next center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_prefix_large (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) (ht : 200*z≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) :
    Q 13 x^2≤b^10*Q 2 ((3*t+14)/5) := by
  obtain ⟨d,h₁,h₂,ha⟩ := h.fb_mixed_prefix hx hy hz hl (by omega) hc hf hg hh hi
  obtain ⟨i,hi',h₃,h₄⟩ := ceil_mul (by omega : 0<d) (by omega : 0<(3*t+14)/5)
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi' (.inl (by decide))
    h₃ (by omega) (by omega : t≤2*((3*t+14)/5)) (by omega) hj
  rw [Nat.pow_succ b 9,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.fb_mixed_middle (h : Prior n) (hy : 1000≤y) (hz : 2*y≤z)
    (ht : 40*z≤t) (hn : 26*t<n)
    (hf : Q 2 y≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) :
    Q 13 y≤b^3*Q 3 ((t+2)/3) := by
  have h₁ := h.fb_thirteen_five hy (by omega : 26*y≤13*z) (by omega) hf hi
  let d := (13*z+4)/5
  have hd : 13*z≤5*d ∧ 5*d≤13*z+4 := by unfold d;omega
  obtain ⟨i,hi',h₃,h₄⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
  rw [Nat.mul_left_comm i 3] at h₃ h₄
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<5) hi' (.inl (by decide))
    (by omega : (t+2)/3≤i*d) (by omega) (by omega : t≤3*((t+2)/3)) (by omega) hj
  rw [Nat.pow_succ b 2,Nat.mul_assoc]
  exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_prefix_large
#print axioms A211384Rounding.Prior.fb_mixed_middle
