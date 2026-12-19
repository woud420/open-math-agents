import A211384Track22OffsetLThirtyRoute

/-!
# Reducing a quotient of ratio seven by three successive compressions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_thirty_four_fit (hz : 10000≤z) (ht : 186*z≤t) :
    ∃ k w, 0<k ∧ ¬2∣k ∧ 31*z≤4*w ∧ 10*w≤88*z ∧
      (t-1)/3≤3*(k*w) ∧ 4*(k*w)≤2*((t-1)/3) := by
  let X := (t-1)/3
  let d := (31*z+3)/4
  have hd : 31*z≤4*d ∧ 4*d≤31*z+3 := by unfold d;omega
  by_cases hh : X≤9*((88*z)/10)
  · let w := max d ((X+8)/9)
    exact ⟨3,w,by decide,by decide,by unfold w;omega,by unfold w;omega,
      by unfold w X;omega,by unfold w X;omega⟩
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<3*d) (by unfold X;omega : 0<X)
  rw [Nat.mul_left_comm k 3] at h₁ h₂
  have h₃ : 2*(k*d)≤X := by
    by_cases hk' : k≤5
    · have := Nat.mul_le_mul_right d hk';omega
    have := Nat.mul_le_mul_right d (by omega : 6≤k)
    omega
  exact ⟨k,d,hk,ho,hd.1,by omega,h₁,by unfold X at h₃;omega⟩

theorem Prior.off_thirty_four (h : Prior n) (hz : 10000≤z) (ht : 186*z≤t) (hn : 2*t<n)
    (hi : Q 2 (31*z)≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b)
    (hd : 1<d) (hi' : 0< i) (h₁ : 88*z≤10*(i*d)) (h₂ : 7*(i*d)≤62*z) :
    Q 7 d≤b^3*Q 2 ((t+1)/2) := by
  obtain ⟨k,w,hk,ho,hw,hw',h₃,h₄⟩ := off_thirty_four_fit hz ht
  have ha := h.fo_compress hd (by decide : 0<7) hi' (.inl (by decide))
    (by omega : w≤ i*d) (by omega) hw (by omega) hi
  have hb := h.fo_compress (by omega : 1<w) (by decide : 0<4) hk (.inr ho)
    (Nat.le_refl _) h₄ h₃ (by omega) hu
  obtain ⟨j,hj',h₅,h₆⟩ := ceil_mul (by omega : 0<2*(k*w)) (by omega : 0<t)
  rw [Nat.mul_left_comm j 2] at h₅ h₆
  have hc := h.fo_compress (by omega : 1<k*w) (by decide : 0<3) hj' (.inl (by decide))
    (by omega : (t+1)/2≤j*(k*w)) (by omega)
    (by omega : t≤2*((t+1)/2)) hn hj
  rw [Nat.pow_succ' (n:=2),Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hc)))

end A211384Rounding
#print axioms A211384Rounding.off_thirty_four_fit
#print axioms A211384Rounding.Prior.off_thirty_four
