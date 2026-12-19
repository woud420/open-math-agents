import A211384Track22FourOddMiddle

/-!
# Four suitably separated indices with low doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FoCenters (n b a₁ a₂ a₃ t : Nat) : Prop where
  choose : ∃ x y z, a₁≤4*x ∧ a₂≤4*y ∧ a₃≤4*z ∧
    ((3*x≤y ∧ 3*y≤z) ∨ (6*x≤y ∧ 2*y+10≤z)) ∧ 2*z≤t ∧ Q 2 x≤b ∧ Q 2 y≤b ∧ Q 2 z≤b
  last : Q 2 t≤b
  below : 2*t<n
  large : 400000≤a₁
  order : a₁≤a₂ ∧ a₂≤a₃

variable {a₁ a₂ a₃ : Nat}

theorem FoCenters.sixteen (hc : FoCenters n b a₁ a₂ a₃ t) (h : Prior n)
    (hd : 1<d) (hh : 400000*d≤a₁) :
    ∃ w, 1<w ∧ w≤t ∧ Q 16 d≤b^4*Q 2 w := by
  obtain ⟨x,y,z,hx,hy,hz,hr,h₃,h₄,h₅,h₆⟩ := hc.choose
  have hi := hc.below
  rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨u,hu,hl,ha⟩ := h.fo_sixteen (by omega) h₁ (by omega) h₄ h₅ hd (by omega)
    obtain ⟨w,hw,ht,hb⟩ := h.fo_middle (by omega) h₃ hi h₆ hc.last hu
    refine ⟨w,hw,ht,?_⟩
    rw [show 4=2+2 by decide,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)
  obtain ⟨u,w,hu,hl,hw,ht,hb⟩ := h.fo_short (by omega) h₂ h₃ hi h₆ hc.last
  have ha := h.fo_sixteen_wide (by omega) h₁ (by omega) h₄ h₅ hd (by omega) hu hl
  refine ⟨w,hw,ht,?_⟩
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem FoCenters.nine (hc : FoCenters n b a₁ a₂ a₃ t) (h : Prior n)
    (hd : 1<d) (hh : 400000*d≤a₂) :
    ∃ w, 1<w ∧ w≤t ∧ Q 9 d≤b^3*Q 2 w := by
  obtain ⟨x,y,z,hx,hy,hz,hr,h₃,h₄,h₅,h₆⟩ := hc.choose
  have hi := hc.below
  by_cases hh' : 3*y≤z
  · obtain ⟨k,hk,h₇,h₈⟩ := ceil_mul (by omega : 0<5*d) (by omega : 0<y)
    rw [Nat.mul_left_comm k 5] at h₇ h₈
    have ha := h.fo_compress hd (by decide : 0<9) hk (.inl (by decide))
      (Nat.le_refl _) (by omega) h₇ (by omega) h₅
    obtain ⟨w,hw,ht,hb⟩ := h.fo_middle (by omega) h₃ hi h₆ hc.last (by omega : 1<k*d)
    refine ⟨w,hw,ht,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)
  obtain ⟨u,w,hu,hl,hw,ht,hb⟩ := h.fo_short (by omega : 100000≤y)
    (by omega) h₃ hi h₆ hc.last
  obtain ⟨k,hk,h₇,h₈⟩ := ceil_mul (by omega : 0<d) (by omega : 0<u)
  have ha := h.fo_compress hd (by decide : 0<9) hk (.inl (by decide)) h₇ (by omega)
    hu (by omega) h₅
  refine ⟨w,hw,ht,?_⟩
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem FoCenters.five (hc : FoCenters n b a₁ a₂ a₃ t) (h : Prior n)
    (hd : 1<d) (hh : 400000*d≤a₃) :
    ∃ w, 1<w ∧ w≤t ∧ Q 5 d≤b^2*Q 2 w := by
  obtain ⟨x,y,z,hx,hy,hz,hr,h₃,h₄,h₅,h₆⟩ := hc.choose
  exact h.fo_middle (by omega) h₃ hc.below h₆ hc.last hd

end A211384Rounding
#print axioms A211384Rounding.FoCenters.sixteen
#print axioms A211384Rounding.FoCenters.nine
#print axioms A211384Rounding.FoCenters.five
