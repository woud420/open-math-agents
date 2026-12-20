import A211384Track22FiniteTieMassLarge

/-!
# The binary length is little o of the three halves power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieMassCap.succ (h : TieMassCap b w) (hb : 100≤b) :
    ∃ u, TieMassCap (b+1) u := by
  let E := (b+1)*(w^2+4)
  refine ⟨E^2+2,?_⟩
  intro x hx hu
  obtain ⟨d,hd,ht,hh⟩ := tie_mass_interval (by decide : 2≤2) (by omega : 2≤x)
  have hm := tie_mass_small_sum (by omega : 0<d) w
  have he := tie_mass_log hx
  have hv : (b+1)*tieBits x≤(b+1)*tieMassLarge d w+E*x := by
    unfold E
    rw [Nat.mul_assoc (b+1) (w^2+4),←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_right (w^2) ht
    rw [show tieBits 2=2 by decide] at hh
    nlinarith
  have ha := Nat.le_trans (h.large hb d)
    (Nat.mul_le_mul_left (99^2) (Nat.pow_le_pow_left ht 3))
  have hc : (E*x)^2≤1^2*x^3 := by
    rw [Nat.mul_pow,Nat.one_pow,Nat.one_mul,show x^3=x*x^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left hv 2) (tie_mass_add ha hc)

theorem tie_mass_subcritical (b : Nat) :
    ∃ w, ∀ x : Nat, w≤x → (b*tieBits x)^2≤x^3 := by
  have aux : ∀ t, 100≤t → ∃ w, TieMassCap t w := by
    intro t ht
    induction ht with
    | refl =>
      exact ⟨1,fun x hx _=>by rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (tie_mass_universal hx)⟩
    | step ht ih =>
      obtain ⟨w,h⟩ := ih
      exact h.succ ht
  obtain ⟨w,h⟩ := aux (100*(b+1)) (by omega)
  refine ⟨w+1,?_⟩
  intro x hx
  have hh := h x (by omega) (by omega)
  rw [Nat.mul_assoc,Nat.mul_pow] at hh
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ b)) 2)
    (Nat.le_of_mul_le_mul_left hh (by decide))

end A211384Rounding
#print axioms A211384Rounding.TieMassCap.succ
#print axioms A211384Rounding.tie_mass_subcritical
