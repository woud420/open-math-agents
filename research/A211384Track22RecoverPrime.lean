import A211384Track22RecoverThird

/-!
# A prime start forces a binary recovery and a separate decrease at repeated doubling
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Miss.prime_scale (h : Miss n p x w b) (ha : Prior n)
    (hn : p*x < n) (hl : Q p x ≤ b) (hp : 2 ≤ p) (hx : 5 ≤ x)
    (hi : x.Prime) : p = 2 := by
  have ho := odd_prime_not_even (prime_iff.mpr hi) (by omega)
  by_contra! he
  exact (h.odd_start ha hn hl (by omega) (by omega) (.inl ho)).2.1 hi

theorem Miss.prime_first (h : Miss n p x w b) (hx : 5 ≤ x) (hi : x.Prime) :
    2 ≤ w ∧ 2 ≤ a (x+1)-a x ∧ a (x+1)-a x < 60 := by
  have ho := odd_prime_not_even (prime_iff.mpr hi) (by omega)
  have ht := divides (show 2 ∣ x-1 by omega)
  have hv := divides (show 2 ∣ x+1 by omega)
  rw [show a 2=3 by decide] at ht hv
  have he := prime_step (prime_iff.mpr hi) (by omega)
  have hg := increases x
  have hu := h.shortfall
  have hm := fees_at_most_two n x w
  have hw := h.cutoff
  have hh := term_mono (show x+1 ≤ x+w by omega)
  refine ⟨?_,by omega,by omega⟩
  by_contra! ha
  rw [show w=1 by omega] at hu
  have hh' := fees_at_most_two n x 1
  omega

theorem Miss.prime_double (h : Miss n 2 x w b) (hl : Q 2 x ≤ b) (hx : 5 ≤ x)
    (hi : x.Prime) (hr : 2*r+1=x) :
    Q 2 (2*r) ≤ Q 2 x ∧ Q 2 x ≤ b ∧ b < Q 2 r := by
  have ht := h.cutoff
  have hh := h.every_divisor (show x < 2*(r+1) by omega) (by omega)
    (by omega : 0 < r+1) (by omega) (Nat.dvd_mul_left ..)
  have he := prime_step (prime_iff.mpr hi) (by omega)
  rw [show x-1=2*r by omega] at he
  have hv := Nat.mul_le_mul_left b (increases r).le
  have hm : b < Q 2 r := by
    by_contra! hs
    have ht' := Nat.mul_le_mul_right (a r) hs
    rw [quot] at ht'
    have hb := q_pos (by decide : 0 < 2) (by omega : 0 < x)
    have hu := Nat.mul_le_mul_left b (show a r+1 ≤ a (r+1) from increases r)
    rw [Nat.mul_add,Nat.mul_one] at hu
    omega
  refine ⟨?_,hl,hm⟩
  apply narrow_order (by omega : 2*r ≤ x) hl
  rw [he,Nat.add_sub_cancel_left,Nat.mul_one]
  have hj := Nat.mul_le_mul_left b (show 1 ≤ a (r+1) from positive (by omega))
  rw [Nat.mul_one] at hj
  have hh' := Nat.le_mul_of_pos_right (Q 2 r) (positive (by omega : 0 < r))
  rw [quot] at hh'
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.prime_scale
#print axioms A211384Rounding.LastFall.Miss.prime_first
#print axioms A211384Rounding.LastFall.Miss.prime_double
