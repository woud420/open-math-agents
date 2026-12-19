import A211384Track22FourBoundThirteenFirst

/-!
# Packing a compressed quotient with a thirteenfold candidate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_pack (h : Prior n) (hz : 1000≤z)
    (hn : 100*z<n) (hg : Q 2 z≤b) (hh : Q 2 (13*z)≤b)
    (hd : 83*z≤10*d) (hu : 3*d≤26*z) (hb : Q 13 x≤b^3*Q 3 d) :
    Q 13 z*Q 13 x≤b^5*Q 11 d := by
  let e := (13*z+6)/7
  have he : 13*z≤7*e ∧ 7*e≤13*z+6 := by unfold e;omega
  have ha : Q 13 z≤b*Q 7 (7*e) := by
    have h₀ := h.row (by decide : 0<7) (by decide : 0<7) (by omega : 1<e)
      (.inl (by decide)) (by omega)
    have h₁ := Nat.mul_le_mul_right (a z) hg
    rw [quot] at h₁
    have h₂ := Nat.mul_le_mul_left (Q 7 e) (Nat.le_trans (term_mono (by omega : e≤2*z)) h₁)
    rw [quot,Nat.mul_left_comm] at h₂
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,Nat.mul_assoc]
    exact Nat.le_trans (term_mono he.1) (Nat.le_trans h₂
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₀)))
  have h₂ := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ'] at h₂
  have h₃ := tri_overlap (by omega : 0<d) (Nat.le_refl _)
    (by omega : 3*d≤2*(13*z)) he.1
    (by omega : 7*(7*e)≤11*d) hh
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₃)


theorem Prior.fb_thirteen_pair (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hn : 100*z<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*z)≤b) :
    Q 13 z*Q 13 x≤b^5*Q 11 (25*((z+2)/3)) := by
  let d := (z+2)/3
  have hd : z≤3*d ∧ 3*d≤z+2 := by unfold d;omega
  have hb := h.fb_thirteen_first hx hy hz (by omega) hc hf hg
  have h₁ := h.row (by decide : 0<3) (by decide : 0<25) (by omega : 1<d) (.inl (by decide))
    (by omega)
  exact h.fb_thirteen_pack (by omega) hn hg hh (by omega) (by omega)
    (Nat.le_trans hb (Nat.mul_le_mul_left _ h₁))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_pack
#print axioms A211384Rounding.Prior.fb_thirteen_pair
