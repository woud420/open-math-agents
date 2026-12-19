import A211384Track22FiniteEndSmallMiddle

/-!
# Rescaling for the largest first prime
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem small_18 (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (ht : 2869≤p*(q*(r*x))) (hl : 11≤p) :
    18≤r*x ∧ r*x≠20 := by
  have hp' := odd_prime_not_even hp (by omega)
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  have hn : q≠15 := by intro h15;subst q;have := hq.factors 3 ⟨5,rfl⟩;omega
  have hn' : r≠15 := by intro h15;subst r;have := hr.factors 3 ⟨5,rfl⟩;omega
  by_cases he : x=1
  · subst x
    rw [Nat.mul_one] at ht ⊢
    refine ⟨?_,by omega⟩
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul (by omega : p≤11)
      (Nat.mul_le_mul (by omega : q≤13) (by omega : r≤17))
    omega
  have := Nat.mul_le_mul (by omega : 17≤r) (by omega : 2≤x)
  omega

theorem Prior.small_last (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : 2869≤p*(q*(r*x)))
    (hl : 11≤p) :
    p*(q*(r*x))*modulus (p*(q*(r*x)))≤a u*a v := by
  let m := p/8
  have hp' := odd_prime_not_even hp (by omega)
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  have hn' : p≠15 := by intro h15;subst p;have := hp.factors 3 ⟨5,rfl⟩;omega
  have ha : 8*m≤p ∧ p≤13*m := by unfold m;omega
  have hw := Nat.mul_le_mul_right (q*(r*x)) ha.1
  have hz := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p] at hz
  rw [Nat.mul_assoc] at hw
  have hm := h.small_mod_high hp hq hr hx hi hj hc
    (Nat.le_refl _) he hn (by omega)
  have hy := Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx)
  have hrx := Nat.le_mul_of_pos_right r hx
  obtain ⟨h₃,h₄⟩ := small_18 hp hq hr hx hi hj ht hl
  have h₅ := h.small_13 h₃ h₄ (by omega)
  have h₆ := Nat.mul_le_mul ha.2 (Nat.mul_le_mul_right (r*x)
    (by omega : q≤r*x-2))
  rw [Nat.mul_comm 13,Nat.mul_assoc] at h₆
  have h₂ := Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.mul_assoc m,Nat.mul_comm m 37] at h₂
  have h₁ := h.small_pay (by omega : 0<2*(q*(r*x))) (m:=m) (u:=min u v)
    (by rw [Nat.mul_left_comm m 2];omega) (by omega) (by omega)
  rw [Nat.mul_comm (p*(q*(r*x)))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_trans h₁
      (term_mono (Nat.min_le_left ..))))

end A211384Rounding
#print axioms A211384Rounding.small_18
#print axioms A211384Rounding.Prior.small_last
