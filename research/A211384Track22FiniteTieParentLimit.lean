import A211384Track22FiniteTieParentRaise

/-!
# The binary length is little o of the four thirds power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieParentCap.succ (h : TieParentCap b w) (hb : 100≤b) :
    ∃ u, TieParentCap (b+1) u := by
  let E := (b+1)*(w^2+4)
  refine ⟨(1000*E)^3+2,?_⟩
  intro x hx hu
  obtain ⟨d,hd,ht,hh⟩ := tie_parent_interval (by omega : 2≤x)
  have hm := tie_parent_small (by omega : 0<d) w
  have he := tie_mass_log hx
  have hv : (b+1)*tieBits x≤(b+1)*tieParentSum d w+E*x := by
    unfold E
    rw [Nat.mul_assoc (b+1) (w^2+4),←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_right (w^2) ht
    nlinarith
  have ha := Nat.le_trans (h.raise hb (by omega : 0<d))
    (Nat.mul_le_mul_left (99687^3) (Nat.pow_le_pow_left ht 4))
  rw [←Nat.mul_pow] at ha
  have hc : (1000*E*x)^3≤1^3*x^4 := by
    rw [Nat.mul_pow,Nat.one_pow,Nat.one_mul,show x^4=x*x^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh' := tie_cube_add ha hc
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<1000^3)
  rw [←Nat.mul_pow]
  apply Nat.le_trans _ (Nat.le_trans hh' (by omega))
  apply Nat.pow_le_pow_left
  rw [Nat.mul_assoc 1000 E,Nat.mul_comm 1000,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ hv

theorem tie_parent_subcritical (b : Nat) :
    ∃ w, ∀ x : Nat, w≤x → (b*tieBits x)^3≤x^4 := by
  have aux : ∀ t, 100≤t → ∃ w, TieParentCap t w := by
    intro t ht
    induction ht with
    | refl =>
      exact ⟨1,fun x hx _=>by rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (tie_parent_universal hx)⟩
    | step ht ih =>
      obtain ⟨w,h⟩ := ih
      exact h.succ ht
  obtain ⟨w,h⟩ := aux (100*(b+10)) (by omega)
  refine ⟨w+1,?_⟩
  intro x hx
  have hh := h x (by omega) (by omega)
  rw [Nat.mul_assoc,Nat.mul_pow] at hh
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right b 10)) 3)
    (Nat.le_of_mul_le_mul_left hh (by decide))

end A211384Rounding
#print axioms A211384Rounding.TieParentCap.succ
#print axioms A211384Rounding.tie_parent_subcritical
