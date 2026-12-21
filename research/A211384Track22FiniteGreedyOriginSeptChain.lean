import A211384Track22FiniteGreedyOriginSeptLiftedBound

/-!
# The four powers of the tripled index paid by two larger values
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_sept_chain {Y B C D E F T V : Nat}
    (h₁ : T*T≤D*Y) (h₂ : T*B≤E*Y) (h₃ : T*E≤F*Y)
    (h₄ : D*V≤C*B) (hb : 0<B) :
    T^4*V≤F*C*Y^3 := by
  apply Nat.le_of_mul_le_mul_right _ hb
  have h₅ : T*(T*B)≤F*Y*Y :=
    le_trans (Nat.mul_le_mul_left _ h₂) (by
      rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ h₃)
  calc
    T^4*V*B = (T*T)*(T*(T*B))*V := by ring
    _ ≤ (D*Y)*(F*Y*Y)*V := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₅)
    _ = F*Y^3*(D*V) := by ring
    _ ≤ F*Y^3*(C*B) := Nat.mul_le_mul_left _ h₄
    _ = F*C*Y^3*B := by ac_rfl

theorem Prior.origin_sept_chain (h : Prior n) (hx : 10≤x) (hn : 46*x<n) :
    a (3*x)^4*a (5*((9*x+1)/2))≤a (46*x)^2*a x^3 := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3) (by omega : 1<x) (.inl (by decide))
    (by omega)
  have h₂ := h.product (by decide : 0<3) (by decide : 0<5) (by omega : 1<x) (.inl (by decide))
    (by omega)
  have h₃ := h.product (by decide : 0<3) (by decide : 0<15) (by omega : 1<x) (.inl (by decide))
    (by omega)
  have h₄ := h.product (by decide : 0<2) (by decide : 0<5) (by omega : 1<(9*x+1)/2)
    (.inr (by decide)) (by omega)
  rw [show 3*(5*x)=15*x by omega] at h₂
  have h₅ := A211384Rounding.origin_sept_chain h₁ h₂ h₃
    (le_trans (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(3*x)≤2*((9*x+1)/2))))
      (le_trans h₄ (Nat.mul_le_mul_left _ (term_mono (by omega : (9*x+1)/2≤5*x)))))
    (positive (by omega : 0<5*x))
  rw [Nat.pow_two]
  exact le_trans h₅ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (term_mono (by omega)) (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.origin_sept_chain
#print axioms A211384Rounding.Prior.origin_sept_chain
