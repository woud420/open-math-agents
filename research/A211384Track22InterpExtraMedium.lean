import A211384Track22InterpExtraFold

/-!
# Explicit placements for the medium-size prime factors
-/
namespace A211384Rounding

variable {r s u v : Nat}

theorem interp_extra_medium (hr : r≤u*3) (hr' : r≤v*4)
    (hu : 0<u) (hv : 0<v) (hs : 0<s)
    (h₁ : 2*u*(s+(if 2∣u then 5 else 2))+8≤r*s)
    (h₂ : 3*v*(s+(if 2∣v then 7 else 3))<r*s) : ExtraStraight r s := by
  have ha (x d : Nat) (hd : 0<d) :
      ∃ y, 0<y ∧ (¬2∣x ∨ ¬2∣y) ∧ s≤y*d ∧ y*d≤s+(if 2∣x then 2*d-1 else d-1) := by
    by_cases hh : 2∣x
    · simp only [hh, ↓reduceIte]
      obtain ⟨y,hy,ho,hj,hk⟩ := interp_odd_near hd hs
      exact ⟨y,hy,.inr ho,hj,by omega⟩
    simp only [hh, ↓reduceIte]
    obtain ⟨y,hy,hj,hk⟩ := ceil_mul hd hs
    exact ⟨y,hy,.inl (by decide),hj,by omega⟩
  obtain ⟨k,hk,ho,hb,hc⟩ := ha u 3 (by decide)
  obtain ⟨j,hj,ho',hb',hc'⟩ := ha v 4 (by decide)
  obtain ⟨i,hi,hi',hl,hh⟩ := interp_odd_near (by decide : 0<2)
    (Nat.mul_pos hu (Nat.mul_pos hk (by decide : 0<3)))
  have hd := Nat.mul_le_mul_left (2*u) hc
  have he := Nat.mul_le_mul_left (3*v) hc'
  rw [Nat.mul_assoc] at hd he
  simp only [Nat.reduceMul,Nat.reduceSub] at hd he
  refine ⟨3,2,by decide,by decide,
    ⟨u,k,i,hu,hk,hi,ho,.inr hi',hr,hb,hl,by omega⟩,
    ⟨v,j,v*(j*4),hv,hj,Nat.mul_pos hv (by omega),ho',.inl (by decide),hr',hb',?_,?_⟩⟩
  · rw [Nat.mul_one];exact Nat.le_refl _
  rw [Nat.mul_one];omega

theorem interp_extra_small_prime (hp : IsPrime r) (hl : 5≤r) (hu : r<32) :
    r=5 ∨ r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31 := by
  have ho := odd_prime_not_even hp (by omega)
  have ht : ¬3∣r := by intro hh;have := hp.factors 3 hh;omega
  by_cases he : 5∣r
  · have := hp.factors 5 he
    omega
  have hh : ∀ i : Fin 32, 5≤i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨
      i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  exact hh ⟨r,hu⟩ hl ho ht he

end A211384Rounding
#print axioms A211384Rounding.interp_extra_medium
#print axioms A211384Rounding.interp_extra_small_prime
