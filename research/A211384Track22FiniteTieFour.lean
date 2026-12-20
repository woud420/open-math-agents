import A211384Track22FiniteTieFarResult

/-!
# Identifying the four-prime supports with fewer than four odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_four_support (hz : 0<z) (ht : SmallFour z) (hf : ¬SpanOdd z) :
    ∃ r s t x, IsPrime r ∧ IsPrime s ∧ IsPrime t ∧ 3≤r ∧ r<s ∧ s<t ∧
      0<x ∧ 2∣x ∧ OddSupport r s t x ∧ z=r*(s*(t*x)) := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hl,hi,hj⟩ := ht
  have hp : p=2 := by
    by_contra ho
    exact hf ⟨p,r,s,t,fp,fr,fs,ft,by have := fp.prime.large;omega,hl,hi,hj⟩
  subst p
  obtain ⟨x,hx⟩ := fr.triple fs ft hi hj
  rw [Nat.mul_assoc,Nat.mul_assoc] at hx
  have h₁ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (show 0<r*(s*(t*x)) by omega)))
  have h₂ := fp.dvd
  rw [hx] at h₂
  have h₃ := (Nat.prime_two.dvd_mul.mp h₂).resolve_left (odd_prime_not_even fr.prime hl)
  have h₄ := (Nat.prime_two.dvd_mul.mp h₃).resolve_left (odd_prime_not_even fs.prime (by omega))
  have h₅ := (Nat.prime_two.dvd_mul.mp h₄).resolve_left (odd_prime_not_even ft.prime (by omega))
  refine ⟨r,s,t,x,fr.prime,fs.prime,ft.prime,hl,hi,hj,h₁,h₅,?_,hx⟩
  intro i' h₆ h₇ h₈
  have hv : Factor z i' := ⟨h₆, by rw [hx];exact h₈⟩
  have hh := h₆.large
  by_contra ho
  apply hf
  by_cases h₁ : i'<r
  · exact ⟨i',r,s,t,hv,fr,fs,ft,by omega,h₁,hi,hj⟩
  by_cases h₂ : i'<s
  · exact ⟨r,i',s,t,fr,hv,fs,ft,hl,by omega,h₂,hj⟩
  by_cases h₃ : i'<t
  · exact ⟨r,s,i',t,fr,fs,hv,ft,hl,hi,by omega,h₃⟩
  exact ⟨r,s,t,i',fr,fs,ft,hv,hl,hi,hj,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.tie_four_support
