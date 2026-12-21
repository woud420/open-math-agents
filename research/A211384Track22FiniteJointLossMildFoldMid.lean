import A211384Track22FiniteJointLossMildFold

/-!
# Paying for a third projected pair involving one fifth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointFoldRow.large (h : JointFoldRow x i) : 8≤jointFoldBase x i := by
  have := h.high
  exact le_trans (by decide : 8≤a 10) (term_mono (by omega))

theorem Prior.joint_fold_low (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hd : JointFoldRow x d) (ho : ¬2∣d)
    (hs : 5*d≤2*i) :
    jointFold x i*a (2*x)≤a (5*x-1)*jointFoldBase x d := by
  have hv := hd.high
  have h₁ := hd.pos hx
  have h₂ := h.origin_join (by decide : 0<2) (by omega : 1<2*(x/d))
    h₁ (.inr ho) (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd.dvd] : 2*x≤d*(2*(x/d)))
    (by rw [Nat.mul_left_comm d 2,Nat.mul_div_cancel' hd.dvd];omega : 2*(d*(2*(x/d)))≤5*x-1)
    (by omega)
  have h₃ := Nat.mul_le_mul_right (a (2*(x/d))) h₂
  rw [Nat.mul_right_comm (Q ..),quot] at h₃
  exact le_trans (Nat.mul_le_mul_right _ (term_mono (hi.smaller hd hx hs))) h₃

theorem Prior.joint_fold_mid (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hd : JointFoldRow x d) (ho : ¬2∣d)
    (hs : 5*d≤4*i) (hl : 13≤d) :
    jointFold x i*a (2*x)^2≤a (5*x-1)^2*jointFoldBase x d := by
  have hv := hd.high
  have h₁ := hd.pos hx
  have h₂ := h.origin_join (by decide : 0<2) (by omega : 1<2*(x/d))
    h₁ (.inr ho) (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd.dvd] : 2*x≤d*(2*(x/d)))
    (by rw [Nat.mul_left_comm d 2,Nat.mul_div_cancel' hd.dvd];omega : 2*(d*(2*(x/d)))≤5*x-1)
    (by omega)
  obtain ⟨k,hk,hk₁,hk₂⟩ : ∃ k,0<k ∧ ¬2∣k ∧ d≤2*k ∧ 8*k<5*d := by
    have h₃ := hd.pos hx
    exact ⟨(d+1)/4*2+1,by omega,by omega,by omega,by omega⟩
  have h₃ := Nat.mul_le_mul_right (x/d) hk₂.1
  rw [Nat.mul_div_cancel' hd.dvd,Nat.mul_assoc] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right hk₂.2 (by omega : 0<x/d)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_div_cancel' hd.dvd] at h₄
  have h₅ := h.origin_join (by decide : 0<2) (by omega : 1<4*(x/d))
    hk (.inr hk₁) (by rw [Nat.mul_left_comm k 4];omega : 2*x≤k*(4*(x/d)))
    (by rw [Nat.mul_left_comm k 4];omega : 2*(k*(4*(x/d)))≤5*x-1)
    (by omega)
  have h₆ := Nat.mul_le_mul_right (a (2*(x/d))) (Nat.mul_le_mul h₂ h₅)
  rw [Nat.mul_mul_mul_comm,Nat.mul_right_comm _ _ (a (2*(x/d))),Nat.mul_right_comm (Q ..) (Q ..),
    quot,show 2*(2*(x/d))=4*(x/d) by omega,Nat.mul_comm (a (4*(x/d))),quot] at h₆
  rw [Nat.pow_two,Nat.pow_two]
  exact le_trans (Nat.mul_le_mul_right _
    (term_mono (by have := hi.smaller hd hx hs;omega : 10*(x/i)≤2*(4*(x/d))))) h₆

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_low
#print axioms A211384Rounding.Prior.joint_fold_mid
