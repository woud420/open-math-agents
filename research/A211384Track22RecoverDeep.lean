import A211384Track22RecoverCommon

/-!
# A descent to the third index or a prescribed simultaneous equality
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Miss.deep (h : Miss n 2 x w b) (ha : Prior n)
    (hi : x.Prime) (hr : 2*r+1=x) (hp : (r+1).Prime) (hx : 79 ≤ x)
    (hn : x+2<n) (hk : 3*k=x-1) (hu : a r = c*u) (hv : a k = c*v) :
    ∃ t, Q 2 r = (t+1)*a (r+1)+3 ∧
      (a (k+1) ≤ (t+1)*((a (k+1)-a k)*u)^2 ∨ Earlier x ∨
        (k+1).Prime ∧ a (k+1)=a k+1 ∧ a r=2*a k ∧ t=0 ∧
        Q 3 (k+1)=4*a (k+1) ∧ Q 3 k=4*a k+8) := by
  obtain ⟨t,ht,hm,_⟩ := h.dual ha hi hr hp (by omega) hn hk
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  refine ⟨t,hm,?_⟩
  by_cases hs : a (k+1) ≤ (t+1)*((a (k+1)-a k)*u)^2
  · exact .inl hs
  obtain ⟨h₁,h₂,_⟩ := h.prime_position hi hr hp (by omega)
  obtain ⟨hh,hg,h₃,h₄⟩ := half_fall (by omega) (by omega) hk hp hm (by omega) hu hv
    (lt_of_not_ge hs)
  right
  by_cases he : (k+1).Prime
  · refine .inr ⟨he,hh,hg,h₃,?_,?_⟩
    · apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < k+1))
      rw [quot,show 3*(k+1)=x+2 by omega,h₄,Nat.pow_two,Nat.mul_assoc]
    apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < k))
    rw [quot,hk]
    rw [h₂,h₁,hh,show 4*(a k+1)^2=(4*a k+8)*a k+4 by ring] at h₄
    omega
  left
  refine ⟨k+1,by omega,by omega,he,by omega,by omega,?_⟩
  rw [←a_eq,←a_eq,Nat.add_sub_cancel]
  exact hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.deep
