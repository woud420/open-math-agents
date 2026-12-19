import A211384Track22FiniteEndSmallFirst

/-!
# The two remaining rows with least prime below eleven
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem Prior.small_37 (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : p≤7) (hj : q<y) (ht : 2869≤p*(q*y))
    (he : 5*(p*(q*y))≤6*v) (hn : v<n) :
    p*(q*y)≤37*a y := by
  have hz := Nat.mul_le_mul_right y (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p] at hz
  have hh := Nat.mul_le_mul_right y (Nat.mul_le_mul hl (Nat.le_of_lt hj))
  rw [Nat.mul_assoc p] at hh
  have hd : 14≤y := by
    apply Nat.le_of_not_lt
    intro hy
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 7 (by omega : y≤13)) (by omega : y≤13)
    omega
  exact Nat.le_trans hh (h.small_7 hd (by omega))

theorem Prior.small_wide (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (_hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : 2869≤p*(q*(r*x)))
    (hl : p=2 ∨ p=3) (hf : 11≤q) :
    p*(q*(r*x))*modulus (p*(q*(r*x)))≤a u*a v := by
  obtain ⟨k,hk,ho,ha,hb⟩ := small_wide_fit hl hq hr hf hj
  have hw := small_fit_scale (p:=p) (q:=q) (x:=x) hb
  have hz := Nat.mul_le_mul_right (q*(r*x)) hp.large
  have hm := h.small_mod_fit hp hq hr hx hc hk (.inr ho) ha
    (by omega : q*(r*x)≤u) (by omega : p*(k*(q*x))≤v/2) (by omega)
  have h₁ := h.small_pay (by omega : 0<v/2)
    (by omega : 2*(1*(v/2))≤v) (by omega) hn
  have h₂ := h.small_37 hp hq (by omega)
    (Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_right _ hx)) ht he hn
  rw [Nat.mul_comm (p*(q*(r*x)))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h₁)

theorem Prior.small_middle (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : 2869≤p*(q*(r*x)))
    (hl : p=5 ∨ p=7) :
    p*(q*(r*x))*modulus (p*(q*(r*x)))≤a u*a v := by
  obtain ⟨k,hk,ha,hb⟩ := small_middle_fit hl hq hr hi hj
  have hw := small_fit_scale (p:=p) (q:=q) (x:=x) hb
  have hz := Nat.mul_le_mul_right (q*(r*x)) (by omega : 5≤p)
  have hm := h.small_mod_fit hp hq hr hx hc hk
    (.inl (odd_prime_not_even hp (by omega))) ha
    (Nat.le_refl _) (by omega : p*(k*(q*x))≤v) hn
  have hy := Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx)
  have h₁ := h.small_pay hy (by omega : 2*(1*(q*(r*x)))≤min u v) (by omega) (by omega)
  have h₂ := h.small_37 hp hq (by omega)
    (Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_right _ hx)) ht he hn
  rw [Nat.mul_comm (p*(q*(r*x)))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_trans h₁
      (term_mono (Nat.min_le_left ..))))

end A211384Rounding
#print axioms A211384Rounding.Prior.small_37
#print axioms A211384Rounding.Prior.small_wide
#print axioms A211384Rounding.Prior.small_middle
