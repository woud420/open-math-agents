import A211384Track22FiniteSlotDescent
import A211384Track22FiniteOriginBlock

/-!
# A half-index comparison including eleven and thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.half_eleven (h : Prior n) (hx : 1<x) (hn : 60*x<n) :
    a (11*x)^3≤a (60*x)*a (45*x)*a x := by
  have h₁ := h.product (by decide : 0<5) (by decide : 0<3) hx (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<5) (by decide : 0<4)
    (by omega : 1<3*x) (.inl (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<5*x) (.inl (by decide)) (by omega)
  have h₄ := term_mono (by omega : 11*x≤5*(3*x))
  have h₅ := term_mono (by omega : 11*x≤4*(3*x))
  rw [show 3*(3*(5*x))=45*x by omega,show 3*(5*x)=5*(3*x) by omega] at h₃
  rw [show 5*(4*(3*x))=60*x by omega] at h₂
  have hh := Nat.mul_le_mul (Nat.mul_le_mul h₂ h₃) h₁
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*(3*x)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<5*x))
    (positive (by omega : 0<3*x)))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₅) h₄))) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))))

theorem Prior.half_odd_large (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (hl : 7≤p) (hi : p<r) (hx : 1<x) (hd : p*(r*x)≤2*w) (hn : w<n) :
    a (p*x)^3≤a w*a w*a x := by
  have h₁ := lane_small_prime hp (by omega)
  have h₂ := lane_small_prime hr (by omega)
  by_cases he : p=11 ∧ r=13
  · obtain ⟨rfl,rfl⟩ := he
    exact Nat.le_trans (h.half_eleven hx (by omega)) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))
  obtain ⟨j,k,hj,hk,ho,he',hv,ht⟩ : ∃ j k, 0<j ∧ 0<k ∧ ¬2∣k ∧ ¬2∣j ∧
      p≤k*j ∧ 2*(k*(k*j))≤p*r ∧ j≤k := by
    by_cases ha : 29≤p
    · let m := if 2∣Nat.sqrt p then Nat.sqrt p+1 else Nat.sqrt p+2
      have hs := Nat.sqrt_le p
      have hs' := Nat.lt_succ_sqrt p
      have hm : Nat.sqrt p+1≤m ∧ m≤Nat.sqrt p+2 ∧ ¬2∣m := by unfold m;split <;> omega
      have hi' := Nat.le_trans (Nat.le_of_lt hs') (Nat.mul_le_mul hm.1 hm.1)
      refine ⟨m,m,by omega,by omega,hm.2.2,hm.2.2,hi',?_,Nat.le_refl _⟩
      by_cases hu : m≤7
      · have := Nat.mul_le_mul hu (Nat.mul_le_mul hu hu)
        have := Nat.mul_le_mul ha (by omega : 31≤r)
        omega
      have h₃ : m*m≤2*p := by nlinarith [Nat.mul_le_mul hm.2.1 hm.2.1]
      have h₄ : 4*m≤r := by
        have hs'' : 7≤Nat.sqrt p := by unfold m at hu;split at hu <;> omega
        nlinarith
      rw [←Nat.mul_assoc m]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m h₃))
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*(2*p*m)=p*(2*2*m)))
          (Nat.mul_le_mul_left p h₄))
    by_cases hb : p=7
    · have := Nat.mul_le_mul hl (by omega : 11≤r)
      exact ⟨3,3,by decide,by decide,by decide,by decide,by omega,by omega,by omega⟩
    by_cases hc : p≤13
    · have := Nat.mul_le_mul (by omega : 11≤p) (by omega : 17≤r)
      exact ⟨3,5,by decide,by decide,by decide,by decide,by omega,by omega,by omega⟩
    have := Nat.mul_le_mul (by omega : 17≤p) (by omega : 19≤r)
    exact ⟨5,5,by decide,by decide,by decide,by decide,by omega,by omega,by omega⟩
  have ha := Nat.mul_le_mul_right x ht.1
  rw [Nat.mul_assoc 2,Nat.mul_assoc k,Nat.mul_assoc k,Nat.mul_assoc p] at ha
  have hb := Nat.mul_le_mul_right (k*(j*x)) ht.2
  have hc := Nat.mul_le_mul_right x hv
  rw [Nat.mul_assoc] at hc
  exact Nat.le_trans (Nat.pow_le_pow_left (term_mono hc) _)
    (Nat.le_trans (h.corner_cube hx hj hk ho he' (by omega) (by omega))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.half_eleven
#print axioms A211384Rounding.Prior.half_odd_large
