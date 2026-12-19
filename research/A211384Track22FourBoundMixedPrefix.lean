import A211384Track22FourBoundMixedFit

/-!
# Overlapping two contributions at thirteen times the final deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_prefix (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) (hn : 40*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) :
    ∃ d, 9*z≤d ∧ d≤13*z ∧ Q 13 x^2≤b^9*Q 3 d := by
  obtain ⟨i,j,u,v,k,hi',ho,hj,ho',hk,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    fb_mixed_fit (by omega : 1000≤y) hz hl
  have ha := h.fb_thirteen_first hx hy hz (by omega) hc hf hg
  have hb := h.fo_compress (by omega : 1<(z+2)/3) (by decide : 0<3) hk (.inl (by decide))
    h₃ h₅ h₁ (by omega) hh
  have hc' := h.fo_compress (by omega : 1<(z+2)/3) (by decide : 0<3) hk (.inl (by decide))
    h₄ h₅ h₂ (by omega) hh
  have hi₁ := h.row (by decide : 0<2) hi' (by omega : 1<u) (.inr ho) (by omega)
  have hi₂ := h.row (by decide : 0<2) hj (by omega : 1<v) (.inr ho') (by omega)
  have hi₃ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hi₁)))
  have hi₄ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hc' (Nat.mul_le_mul_left _ hi₂)))
  have hi₅ := Nat.mul_le_mul hi₄ hi₃
  rw [←Nat.mul_assoc (b^3),←Nat.mul_assoc (b^3),←Nat.pow_succ,Nat.mul_mul_mul_comm,
    ←Nat.pow_add,←Nat.pow_two] at hi₅
  refine ⟨i*u,h₆,by omega,?_⟩
  have hi₆ := tri_overlap (by omega : 0<i*u) (Nat.le_refl _) h₇ h₈ h₉ hi
  rw [Nat.pow_succ b 8,Nat.mul_assoc]
  exact Nat.le_trans hi₅ (Nat.mul_le_mul_left _ hi₆)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_prefix
