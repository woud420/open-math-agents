import A211384Track22FourBoundThirteenRatio

/-!
# Compressing a thirteenfold quotient through two low intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_first (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y) (hz : 2*y+10≤z)
    (hn : 26*z<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) :
    Q 13 x≤b^3*Q 3 ((z+2)/3) := by
  by_cases hz' : 12*y≤5*z ∧ 2*z<5*y+20
  · let d := (21*y+99)/100
    have hd : 21*y≤100*d ∧ 100*d≤21*y+99 := by unfold d;omega
    have ha := h.fb_thirteen_five_wide hx hy (by omega) hc hf
    have hb := h.fo_compress (by omega : 1<d) (by decide : 0<5) (by decide : 0<4) (.inl (by decide))
      (by omega : (z+2)/3≤4*d) (by omega) (by omega : z≤3*((z+2)/3)) (by omega) hg
    rw [Nat.pow_succ b 2,Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)
  let d := (y+4)/5
  have h₁ : y≤5*d ∧ 5*d≤y+4 := by unfold d;omega
  have ha := h.fb_thirteen_five hx hy (by omega) hc hf
  obtain ⟨i,hi,h₃,h₄⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<z)
  rw [Nat.mul_left_comm i 3] at h₃ h₄
  have h₅ : 5*(i*d)≤2*z := by
    by_cases ht : i≤4
    · have := Nat.mul_le_mul_right d ht
      omega
    have ht' := Nat.mul_le_mul_right d (by omega : 5≤i)
    by_cases hu : i≤5
    · have := Nat.mul_le_mul_right d hu
      omega
    have hv := Nat.mul_le_mul_right d (by omega : 6≤i)
    omega
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<5) hi (.inl (by decide))
    (by omega : (z+2)/3≤i*d) h₅ (by omega : z≤3*((z+2)/3)) (by omega) hg
  rw [Nat.pow_succ b 2,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_first
