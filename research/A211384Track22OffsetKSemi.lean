import A211384Track22OffsetKStrict

/-!
# Bounding the greedy modulus at an odd semiprime by its half index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_half_pair (hr : 3≤r) (hs : r≤s) (he : r*s=2*z+1)
    (hx : 2*x=r-1) (hy : 2*y≤s+1) : 2*x*y≤z := by
  have hh := Nat.mul_le_mul_left (2*x) hy
  rw [Nat.mul_left_comm (2*x) 2 y,hx,Nat.mul_add,Nat.mul_one,
    Nat.sub_mul r 1 s,Nat.one_mul] at hh
  rw [hx]
  have h₁ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  omega

theorem offset_pair_terms (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (hh : 5≤r) (hl : r≤s) (he : r*s=2*z+1) (hn : z<n) :
    a (r-1)*a (s-1)≤3*a z := by
  obtain ⟨x,y,hx,hy,he',hd,hu,ho⟩ := split_offset hr hs (by omega) hl
  have hv := offset_half_pair (by omega) hl he he' hu
  have hi : x*(y*2)≤z := Nat.le_trans (by apply Nat.le_of_eq;ac_rfl) hv
  have hm := h.product hx hy (by decide : 1<2) (.inr ho) (Nat.lt_of_le_of_lt hi hn)
  rw [Nat.mul_comm y 2,Nat.mul_comm x 2,he',show a 2=3 by decide,
    Nat.mul_comm (a (x*_))] at hm
  rw [Nat.mul_comm y 2] at hi
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hd))
    (Nat.le_trans hm (Nat.mul_le_mul_left _ (term_mono hi)))

theorem offset_semi_large (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (hh : 5≤r) (hl : r≤s) (hu : 7≤s) (he : r*s=2*z+1) (hn : z<n) :
    modulus (r*s)≤4*a z := by
  have h₁ := term_mono (by omega : 4≤r-1)
  have h₂ := term_mono (by omega : 6≤s-1)
  rw [show a 4=6 by decide] at h₁
  rw [show a 6=12 by decide] at h₂
  have h₃ : 6*a r≤7*a (r-1) := by rw [prime_step hr (by omega)];omega
  have h₄ : 12*a s≤13*a (s-1) := by rw [prime_step hs (by omega)];omega
  have hv := offset_pair_terms h hr hs hh hl he hn
  have hm := Nat.mul_le_mul h₃ h₄
  rw [Nat.mul_mul_mul_comm 6,Nat.mul_mul_mul_comm 7] at hm
  exact Nat.le_trans (semi_mod hr hs) (by omega)

theorem offset_semi (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (he : r*s=2*z+1) (hn : z<n) : modulus (2*z+1)≤4*a z := by
  have h₁ : 3≤r := by
    have hh := hr.large
    by_cases hh : r=2
    · subst r;omega
    omega
  have h₂ : 3≤s := by
    have hh := hs.large
    by_cases hh : s=2
    · subst s;omega
    omega
  have hv (r s : Nat) (hr : IsPrime r) (hs : IsPrime s)
      (hh : 3≤r) (hl : r≤s) (he : r*s=2*z+1) : modulus (2*z+1)≤4*a z := by
    rw [←he]
    have ho := odd_prime_not_even hr hh
    have ho' := odd_prime_not_even hs (by omega)
    by_cases ht : r=3
    · subst r
      have hv := semi_mod hr hs
      rw [show a 3=4 by decide] at hv
      exact Nat.le_trans hv (Nat.mul_le_mul_left _ (term_mono (by omega)))
    by_cases ht : 7≤s
    · exact offset_semi_large h hr hs (by omega) hl ht he hn
    have : r=5 := by omega
    have : s=5 := by omega
    subst r s
    have : z=12 := by omega
    subst z
    rw [show 5*5=5*5^1 by decide,power_modulus hs,Nat.pow_one]
    exact Nat.le_trans (term_mono (by decide : 5≤12))
      (Nat.le_mul_of_pos_left _ (by decide : 0<4))
  rcases Nat.le_total r s with hl|hl
  · exact hv r s hr hs h₁ hl he
  exact hv s r hs hr h₂ hl (by rw [Nat.mul_comm];exact he)

end A211384Rounding
#print axioms A211384Rounding.offset_half_pair
#print axioms A211384Rounding.offset_pair_terms
#print axioms A211384Rounding.offset_semi_large
#print axioms A211384Rounding.offset_semi
