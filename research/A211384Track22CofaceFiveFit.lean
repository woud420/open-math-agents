import A211384Track22CofaceFive

/-!
# A common multiple for the two larger prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_five_fit (hp : IsPrime p) (hq : IsPrime q)
    (hl : 7≤p) (hi : p<q) :
    ∃ m u v, 0<m ∧ 0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧
      p≤u*m ∧ q≤v*m ∧ 5*(u*(v*m))≤2*(p*q) ∧ 5*m≤2*q := by
  have ho := odd_prime_not_even hp (by omega)
  have hv := odd_prime_not_even hq (by omega)
  have hn : p≠9 := by rintro rfl;have := hp.factors 3 (by decide);omega
  have hn' : q≠9 := by rintro rfl;have := hq.factors 3 (by decide);omega
  have h₁ : q≠15 := by rintro rfl;have := hq.factors 3 (by decide);omega
  by_cases he : q=13
  · subst q
    by_cases hh : p=7
    · subst p
      exact ⟨5,2,3,by decide⟩
    rw [show p=11 by omega]
    exact ⟨5,3,3,by decide⟩
  by_cases hl' : p=13
  · subst p
    let v := (q+4)/5
    exact ⟨5,3,v,by decide,by decide,by unfold v;omega,.inl (by decide),
      by decide,by unfold v;omega,by unfold v;omega,by omega⟩
  let u := (p+3)/4
  let v := 2*((q+3)/8)+1
  have ha : 17*u≤5*p := by unfold u;omega
  have hb : 100*v≤34*q := by unfold v;omega
  refine ⟨4,u,v,by decide,by unfold u;omega,by unfold v;omega,.inr (by unfold v;omega),
    by unfold u;omega,by unfold v;omega,?_,by omega⟩
  have hw := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 5] at hw
  rw [←Nat.mul_assoc u]
  omega

end A211384Rounding
#print axioms A211384Rounding.back_five_fit
