import A211384ABCCommonIndex
import A211384ShiftInterval

/-!
# Removing the consecutive-quotient case at large complementary divisors

For k p − (k−1) q = 1 the earlier indices are (k−1)t and kt
with t = q−p. A unit step with consecutive quotients would make
the whole interval from k(p−1) to kp shorter than a(p)+1.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem aligned {p q k n : ℕ} (hp : 3≤p) (hk : 2≤k)
    (hn : n=k*p) (hn' : n-1=(k-1)*q) :
    p<q ∧ p-1=(k-1)*(q-p) ∧ q-1=k*(q-p) := by
  have hn₀ : k<n := by rw [hn]; exact lt_mul_of_one_lt_right (by omega) (by omega)
  have hq : p<q := by
    by_contra! h'
    have h₀ := Nat.mul_le_mul_left (k-1) h'
    rw [←hn',Nat.sub_mul,one_mul,←hn] at h₀
    omega
  have hnp : p≤n := by rw [hn];exact Nat.le_mul_of_pos_left _ (by omega)
  have ht : p-1=(k-1)*(q-p) := by
    rw [Nat.mul_sub,←hn',Nat.sub_mul,one_mul,←hn]
    omega
  rw [Nat.sub_mul,one_mul] at ht
  exact ⟨hq,by rw [Nat.sub_mul,one_mul];exact ht,by omega⟩

theorem unbalanced :
    ∀ᶠ p : ℕ in atTop, ∀ q k n U V : ℕ, p.Prime → q.Prime → 2≤k →
      n=k*p → n-1=(k-1)*q → a n=a (n-1)+1 → a n=a p*U → a (n-1)=a q*V →
      U=V+1 → p < (q-p)^1601 := by
  filter_upwards [A211384Shift.polynomial_interval 0,eventually_ge_atTop 3]
    with p hw hp₃ q k n U V hp hq hk hn hn' hu ha hb he
  obtain ⟨hpq,h₁,h₂⟩ := aligned hp₃ hk hn hn'
  have hx := OMA.A211384.prime_increment _ hp₃ hp
  have hq₃ : 3≤q := by omega
  have hy : 0<a (p-1) := pos _ (by omega)
  obtain ⟨_,hY,_,_,hU,_⟩ := (common hp hq hp₃ hq₃ hk hn hn' hu ha hb).resolve_right
    (by have := Nat.gcd_pos_of_pos_left (a (q-1)) hy;omega)
  have hg := Nat.gcd_pos_of_pos_left (a (q-1)) hy
  have hV := Nat.le_mul_of_pos_left V hg
  have hle : U≤a p := by omega
  have hsmall := Nat.mul_le_mul_left (a p) hle
  rw [←ha,←sq] at hsmall
  have hk' : k≤p := by
    have : k-1≤(k-1)*(q-p) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hn₀ : k<n := by rw [hn]; exact lt_mul_of_one_lt_right (by omega) hp.one_lt
  have hnp : n≤p^2 := by rw [hn,sq]; exact Nat.mul_le_mul_right _ hk'
  have hkp : p≤(q-p)*k := by rw [mul_comm]; omega
  by_contra! ht
  have h₃ := hw (q-p) (n-1) (k-1) (by omega) ht
    (by rw [Nat.sub_add_cancel (by omega), hn, ←mul_assoc,sq]; exact Nat.mul_le_mul_right _ hkp)
    (by omega) (by rw [mul_assoc,mul_left_comm 2]; exact hkp.trans (Nat.mul_le_mul_left _ (by omega)))
  have := increasing (show n-1<n by omega)
  rw [pow_zero,one_mul,show n-1-(k-1)=n-k by omega] at h₃
  omega

#print axioms unbalanced
end A211384Bridge.TwoPrimes
