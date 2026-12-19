import A211384Track22FourOddStart

/-!
# Three successive compressions of a fivefold quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_middle (h : Prior n) (hz : 25*d≤2*z) (ht : 2*z≤t)
    (hn : 2*t<n) (hc : Q 2 z≤b) (hf : Q 2 t≤b) (hd : 1<d) :
    ∃ w, 1<w ∧ w≤t ∧ Q 5 d≤b^2*Q 2 w := by
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<z)
  rw [Nat.mul_left_comm j 3] at h₁ h₂
  have h₃ : 5*(j*d)≤2*z := by
    by_cases hj' : j≤5
    · have := Nat.mul_le_mul_right d hj';omega
    have := Nat.mul_le_mul_right d (by omega : 6≤j)
    omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<2*(j*d)) (by omega : 0<t)
  rw [Nat.mul_left_comm k 2] at h₄ h₅
  have h₆ : 3*(k*(j*d))≤2*t := by
    by_cases hk' : k≤3
    · have := Nat.mul_le_mul_right (j*d) hk';omega
    have := Nat.mul_le_mul_right (j*d) (by omega : 4≤k)
    omega
  have ha := h.fo_compress hd (by decide : 0<5) hj (.inl (by decide))
    (Nat.le_refl _) h₃ h₁ (by omega) hc
  have hb := h.fo_compress (by omega : 1<j*d) (by decide : 0<3) hk (.inl (by decide))
    (Nat.le_refl _) h₆ h₄ hn hf
  refine ⟨k*(j*d),by omega,by omega,?_⟩
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)



theorem Prior.fo_short (h : Prior n) (hy : 100000≤y) (hz : 2*y+10≤z) (ht : 2*z≤t)
    (hn : 2*t<n) (hc : Q 2 z≤b) (hf : Q 2 t≤b) :
    ∃ d w, y≤5*d ∧ 200*d≤43*y ∧ 1<w ∧ w≤t ∧ Q 5 d≤b^2*Q 2 w := by
  let d := (y+4)/5
  have hd : y≤5*d ∧ 5*d≤y+4 := by unfold d;omega
  by_cases hi : 25*d≤2*z
  · obtain ⟨w,hw,he,hv⟩ := h.fo_middle hi ht hn hc hf (by omega)
    exact ⟨d,w,hd.1,by omega,hw,he,hv⟩
  let u := (z+11)/12
  have hu : z≤12*u ∧ 12*u≤z+11 := by unfold u;omega
  let v := max d u
  have hv : y≤5*v ∧ 200*v≤43*y ∧ z≤12*v ∧ 10*v≤z := by unfold v;omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<2*(4*v)) (by omega : 0<t)
  rw [Nat.mul_left_comm k 2] at h₄ h₅
  have h₆ : 3*(k*(4*v))≤2*t := by
    by_cases hk' : k≤3
    · have := Nat.mul_le_mul_right (4*v) hk';omega
    have := Nat.mul_le_mul_right (4*v) (by omega : 4≤k)
    omega
  have ha := h.fo_compress (by omega : 1<v) (by decide : 0<5)
    (by decide : 0<4) (.inl (by decide)) (Nat.le_refl _) (by omega)
    (by omega : z≤3*(4*v)) (by omega) hc
  have hb := h.fo_compress (by omega : 1<4*v) (by decide : 0<3) hk (.inl (by decide))
    (Nat.le_refl _) h₆ h₄ hn hf
  refine ⟨v,k*(4*v),by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_middle
#print axioms A211384Rounding.Prior.fo_short
