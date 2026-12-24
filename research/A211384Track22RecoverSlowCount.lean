import A211384Track22RecoverSlowSum

/-!
# Counting primes in both slow intervals without an estimate for their density
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.mark_bound (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 40 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : b=(2*z+2)/3)
    (hl : b ≤ l) (ht : 4*l ≤ 3*z) :
    (markSet b l).card < 4*Q 2 z := by
  have hh := h.mark_bill hp hz hu hd hb hl ht
  have h₁ := (term_mono ht).trans_lt (h.slow_middle hp (by omega) hu hd)
  have h₂ := term_mono (by omega : 2*z ≤ 4*b)
  have h₃ := term_mono (by omega : (4*l-1)/3 ≤ z)
  have h₄ := term_mono (by omega : b ≤ (4*b-1)/3)
  have h₅ := h.slow_base hp (by omega) (by omega) hd
  rw [←hb] at h₅
  have h₆ := (h.slow_charge hp (by omega) (by omega) hd).2.2.2.2
  have h₇ := Nat.mul_le_mul (by omega : Q 3 q-1 ≤ 2*Q 2 z)
    (by omega : a ((4*l-1)/3)-a ((4*b-1)/3) ≤ a b)
  have h₈ := Nat.mul_le_mul_left (Q 2 z) h₅.le
  rw [quot,Nat.mul_left_comm] at h₈
  rw [Nat.mul_assoc] at h₇
  rw [Nat.mul_add,Nat.mul_one] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a b)
  rw [Nat.mul_assoc]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.mark_bound
