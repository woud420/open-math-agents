import A211384Track22RecoverSlowUniform

/-!
# The prime step at scale four contains a composite step at scale three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem slow_prime (hp : p.Prime) (hl : 3 ≤ p) (hs : 3*s+1=4*p)
    (hh : a s < 2*a p) (ha : a (s-1)+2 ≤ a s) :
    Q 4 (p-1) < Q 4 p ∨ Q 3 s < Q 3 (s-1) := by
  by_contra! he
  obtain ⟨h₁,h₂⟩ := he
  have hx := Nat.mul_le_mul_right (a (p-1)) h₁
  have hy := Nat.mul_le_mul_right (a (s-1)) h₂
  rw [quot] at hx hy
  rw [show 4*(p-1)=3*(s-1) by omega] at hx
  have hg := strict_index (by omega : 3*s < 4*p)
  have hu := Nat.mul_le_mul_left (Q 3 s) ha
  rw [Nat.mul_add,quot] at hu
  rw [←quot 4 p,prime_step (prime_iff.mpr hp) hl,Nat.mul_add,Nat.mul_one] at hg
  have hj : 2*Q 3 s < Q 4 p := by rw [Nat.mul_comm];omega
  have he := Nat.mul_le_mul_right (a (p-1)) hj.le
  rw [Nat.mul_comm 2,Nat.mul_assoc] at he
  have hw := Nat.le_of_mul_le_mul_left (he.trans (hx.trans hy))
    (q_pos (by decide) (by omega))
  rw [prime_step (prime_iff.mpr hp) hl] at hh
  omega

theorem slow_prime_hit (hp : p.Prime) (hl : 25 ≤ p) (hc : p%9=7)
    (hs : 3*s+1=4*p) (hh : a s < 2*a p) :
    Q 4 (p-1) < Q 4 p ∨ Q 3 s < Q 3 (s-1) := by
  exact slow_prime hp (by omega) hs hh (dilated_step (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.slow_prime
#print axioms A211384Rounding.LastFall.slow_prime_hit
