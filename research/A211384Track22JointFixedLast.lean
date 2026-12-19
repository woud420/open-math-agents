import A211384Track22JointFixedMiddle

/-!
# Two terminal doubling quotients at any multiplier from seventeen through twenty-nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_last (h : Prior n) (hz : 10000≤z) (hp : 17≤p) (hp' : p≤29)
    (ht : 2*(p*z)+100≤t) (hn : 2*t<n)
    (hc : Q 2 z≤b) (hi : Q 2 (p*z)≤b) (hj : Q 2 t≤b) :
    Q p z≤b^4*Q 2 ((t+1)/2)^2 := by
  have h₁ := Nat.mul_le_mul_right z hp'
  have h₂ := Nat.mul_le_mul_right z hp
  obtain ⟨y,hy,hy',ha⟩ := h.off_five_three (by omega : 10000≤p*z) ht hn hj
  have hb := h.off_five_steps (by omega : 1<2*z) hy (by omega : 2*(p*z)≤t) hn hi hj
    (by omega) (by change y≤5*(2*z);omega : y≤5^(0+1)*(2*z))
  rw [Nat.pow_one] at hb
  have he := Nat.mul_le_mul_right (a z) hc
  rw [quot] at he
  have hh := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ he)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  apply Nat.le_trans hh
  rw [show 4=(2+2:Nat) by decide,Nat.pow_add,Nat.pow_two,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.fixed_two (h : Prior n) (hd : 1<d)
    (hz : 0<z) (hn : 2*z<n)
    (hi : 0<i) (hj : 0<j) (ho : ¬2∣i) (ho' : ¬2∣j)
    (h₁ : (z+2)/3≤i*d) (h₂ : 2*(i*d)≤j*d) (h₃ : j*d≤z)
    (hc : Q 2 z≤b) : Q 2 d^2≤b*Q 3 ((z+2)/3) := by
  have ha := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  have hb := h.row (by decide : 0<2) hj hd (.inr ho') (by omega)
  have hh := Nat.mul_le_mul ha (term_mono h₁)
  rw [quot] at hh
  have hg := Nat.mul_le_mul hb (Nat.le_trans hh (term_mono h₂))
  rw [quot] at hg
  have hf := Nat.mul_le_mul_right (a z) hc
  rw [quot] at hf
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(z+2)/3))
  rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc b,quot]
  exact Nat.le_trans hg (Nat.le_trans (term_mono (by omega))
    (Nat.le_trans hf (Nat.mul_le_mul_left _ (term_mono (by omega)))))

theorem Prior.fixed_first (h : Prior n) (hx : 10000≤x) (hp : 17≤p) (hp' : p≤29)
    (hy : 2*(p*x)+100≤y) (hz : 6*y≤z) (hu : 2*z+100≤19*y) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hi : Q 2 (p*x)≤b) (hj : Q 2 y≤b) (hh : Q 2 z≤b) :
    Q p x≤b^5*Q 3 ((z+2)/3) := by
  have h₁ := Nat.mul_le_mul_right x hp
  have ha := h.fixed_last hx hp hp' hy (by omega) hc hi hj
  have hb : Q 2 ((y+1)/2)^2≤b*Q 3 ((z+2)/3) := by
    by_cases hv : z≤15*((y+1)/2)
    · exact h.fixed_two (by omega) (by omega) hn (by decide : 0<5) (by decide : 0<11)
        (by decide) (by decide) (by omega) (by omega) (by omega) hh
    exact h.fixed_two (by omega) (by omega) hn (by decide : 0<7) (by decide : 0<15)
      (by decide) (by decide) (by omega) (by omega) (by omega) hh
  rw [Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_last
#print axioms A211384Rounding.Prior.fixed_two
#print axioms A211384Rounding.Prior.fixed_first
