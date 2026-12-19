import A211384Track22FourOddDyadic

/-!
# Transferring the smaller terminal factor with an additional doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_tiny (h : Prior n) (hm : m≤8) (hd : 1<d) (hx : 1000000*d≤w)
    (hi : 1<i) (hh : 1000000*i≤w) (hw : 3*w≤y)
    (hy : 7*y≤x) (ht : 2*x≤t) (hn : 2*t<n)
    (hw' : Q 2 w≤b) (hb : Q 2 y≤b) (hc : Q 2 x≤b) (hf : Q 2 t≤b)
    (he : HighAt (2*t/3) z) : Q m d*Q 2 i≤b^4*Q 2 z := by
  have h₀ : Q m d≤Q 8 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [quot,quot]
    exact term_mono (Nat.mul_le_mul_right d hm)
  obtain ⟨j,z',hj,h₁,hv,h₃,h₄⟩ := fo_first (by omega : 100000≤w) hw
  obtain ⟨l,hl,ho,h₀',h₁'⟩ := odd_above (by omega : 0<d) (by omega : 0<z')
  obtain ⟨k,hk,ho',h₂',h₃'⟩ := odd_above (by omega : 0<i) (by omega : 0<8*(l*d))
  have h₄' := h.row (by decide : 0<8) hl hd (.inr ho) (by omega)
  have h₅' := h.scale twoPrime hi hk (.inr ho') (by omega)
  have h₇' : Q m d*Q 2 i≤b*Q 9 z' := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z'))
    rw [Nat.mul_comm (Q m d),Nat.mul_assoc,Nat.mul_assoc b,quot]
    have hr := Nat.mul_le_mul (Nat.le_trans h₀ h₄') (term_mono h₀')
    rw [quot] at hr
    have hs := Nat.mul_le_mul h₅' (Nat.le_trans hr (term_mono h₂'))
    rw [quot] at hs
    have hh' := Nat.mul_le_mul_right (a w) hw'
    rw [quot] at hh'
    exact Nat.le_trans hs (Nat.le_trans (term_mono (by omega : 2*(k*i)≤2*w))
      (Nat.le_trans hh' (Nat.mul_le_mul_left _ (term_mono h₁))))
  have h₉ := h.fo_compress (by omega : 1<z') (by decide : 0<9) hj (.inl (by decide))
    (Nat.le_refl _) h₄ h₃ (by omega) hb
  have ha : Q 5 (j*z')≤b^2*Q 2 z := by
    let l := j*z'
    have hz : 25*l≤2*x := by unfold l;omega
    have hl : 1<l := by unfold l;omega
    obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<3*l) (by omega : 0<x)
    rw [Nat.mul_left_comm j 3] at h₁ h₂
    have h₃ : 5*(j*l)≤2*x := by
      by_cases hj' : j≤5
      · have := Nat.mul_le_mul_right l hj';omega
      have := Nat.mul_le_mul_right l (by omega : 6≤j)
      omega
    obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<2*(j*l)) (by omega : 0<t)
    rw [Nat.mul_left_comm k 2] at h₄ h₅
    have h₆ : 3*(k*(j*l))≤2*t := by
      by_cases hk' : k≤3
      · have := Nat.mul_le_mul_right (j*l) hk';omega
      have := Nat.mul_le_mul_right (j*l) (by omega : 4≤k)
      omega
    have ha := h.fo_compress hl (by decide : 0<5) hj (.inl (by decide))
      (Nat.le_refl _) h₃ h₁ (by omega) hc
    have hb' := h.fo_compress (by omega : 1<j*l) (by decide : 0<3) hk (.inl (by decide))
      (Nat.le_refl _) h₆ h₄ hn hf
    rw [Nat.pow_two,Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb'
      (Nat.mul_le_mul_left _ (he.best _ (by omega) (by omega)))))
  rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h₇' (Nat.mul_le_mul_left _ (Nat.le_trans h₉ (Nat.mul_le_mul_left _ ha)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_tiny
