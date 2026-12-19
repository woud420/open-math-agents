import A211384Track22OffsetLWideFit

/-!
# The ratio nine can also be reduced to a single doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_wide_four_fit (hx : 10000≤x) (ht : 2*x+20≤t) (hu : 5*x+100≤24*u) :
    ∃ i y, 0< i ∧ 5<y ∧ y≤u ∧ x≤5*y ∧ t≤3*(i*y) ∧ 5*(i*y)≤2*t := by
  let d := (x+4)/5
  have hd : x≤5*d ∧ 5*d≤x+4 := by unfold d;omega
  by_cases h₀ : 25*d≤2*t
  · obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
    rw [Nat.mul_left_comm i 3] at h₁ h₂
    have h₃ : 5*(i*d)≤2*t := by
      by_cases hi' : i≤5
      · have := Nat.mul_le_mul_right d hi';omega
      have := Nat.mul_le_mul_right d (by omega : 6≤ i)
      omega
    exact ⟨i,d,hi,by omega,by omega,hd.1,h₁,h₃⟩
  let y := max d ((t+11)/12)
  have h₁ : t≤12*((t+11)/12) ∧ 12*((t+11)/12)≤t+11 := by omega
  exact ⟨4,y,by decide,by unfold y;omega,by unfold y;omega,by unfold y;omega,
    by unfold y;omega,by unfold y;omega⟩

theorem Prior.off_wide_four (h : Prior n) (hz : 10000≤z) (ht : 6*z+100≤t) (hn : 2*t<n)
    (hi : Q 2 z≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b)
    (hd : 1<d) (hi' : 0< i) (h₁ : 5*z+100≤24*(i*d)) (h₂ : 9*(i*d)≤2*z) :
    Q 9 d≤b^3*Q 2 ((t+1)/2) := by
  obtain ⟨k,w,hk,hw',hw,h₃,h₄,h₅⟩ := off_wide_four_fit hz
    (by omega : 2*z+20≤(t-1)/3) h₁
  have ha := h.fo_compress hd (by decide : 0<9) hi' (.inl (by decide))
    hw h₂ h₃ (by omega) hi
  have hb := h.fo_compress (by omega : 1<w) (by decide : 0<5) hk (.inl (by decide))
    (Nat.le_refl _) h₅ h₄ (by omega) hu
  obtain ⟨j,hj',h₆,h₇⟩ := ceil_mul (by omega : 0<2*(k*w)) (by omega : 0<t)
  rw [Nat.mul_left_comm j 2] at h₆ h₇
  have hc := h.fo_compress (by omega : 1<k*w) (by decide : 0<3) hj' (.inl (by decide))
    (by omega : (t+1)/2≤j*(k*w)) (by omega)
    (by omega : t≤2*((t+1)/2)) hn hj
  rw [Nat.pow_succ' (n:=2),Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hc)))

end A211384Rounding
#print axioms A211384Rounding.off_wide_four_fit
#print axioms A211384Rounding.Prior.off_wide_four
