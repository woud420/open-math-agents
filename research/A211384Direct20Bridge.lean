import A211384Direct20Gap
import A211384GlobalPrimes

/-!
# The square of the quotient gap bounds the earlier interval

Take two odd primes dividing the two adjacent indices in either
order. Their preceding indices may have an arbitrary positive
common multiple strictly below both endpoints.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Global

theorem force_gap (hu : Bad n) (hp : 3≤p) (ho : p<q) (hp' : p.Prime)
    (hq' : q.Prime) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (ht : p-1∣t) (ht' : q-1∣t) (hs : 0<t) (hn : t<n-1) :
    U=V+1 ∨ a q-a p<(U-V)^2 := by
  have hx := pos _ (show 0<p-1 by omega)
  have hy := increasing (show p-1<q-1 by omega)
  have he := hu.2.2.2.2
  have h₁ := residue hp (by omega) hp' hq' hu ha hb
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₂ := (increasing hn).trans_eq hb
  have h₃ := Nat.mul_le_mul_right V (increasing ho).le
  have h₄ : V<U := Nat.lt_of_mul_lt_mul_left (show a p*V<a p*U by omega)
  rw [ha,hb] at he
  rw [OMA.A211384.prime_increment p hp hp',OMA.A211384.prime_increment q (by omega) hq'] at he ⊢
  rw [OMA.A211384.prime_increment q (by omega) hq'] at h₂
  have h₅ := lcm_lower hx hy (term_dvd ht) (term_dvd ht') (pos t hs) h₂
  by_cases hh : U=V+1
  · exact .inl hh
  have h₆ := Nat.le_of_dvd (show 0<U-(V+1) by omega)
    ((Nat.modEq_iff_dvd' h₄).mp h₁.symm)
  rw [Nat.add_sub_add_right]
  exact .inr (forward_gap hx hy he h₅ (by omega))

theorem back_gap (hu : Bad n) (hp : 3≤p) (ho : p<q) (hp' : p.Prime)
    (hq' : q.Prime) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (ht : p-1∣t) (ht' : q-1∣t) (hs : 0<t) (hn : t<n) :
    a q-a p≤(U-V+1)^2 := by
  have hx := pos _ (show 0<p-1 by omega)
  have hy := increasing (show p-1<q-1 by omega)
  have he := hu.2.2.2.2
  have h₁ := residue (by omega) hp hq' hp' hu hb ha
    (Nat.gcd_dvd_right (a (p-1)) _) (Nat.gcd_dvd_left ..)
  have h₂ := (increasing hn).trans_eq hb
  have h₃ := Nat.mul_le_mul_right V (increasing ho).le
  have h₄ : V≤U := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_left (a p) h
    have := hp.trans (increasing.id_le p)
    rw [Nat.mul_succ] at h₀
    omega
  rw [hb,ha] at he
  rw [OMA.A211384.prime_increment p hp hp',OMA.A211384.prime_increment q (by omega) hq'] at he ⊢
  rw [OMA.A211384.prime_increment q (by omega) hq'] at h₂
  have h₅ := lcm_lower hx hy (term_dvd ht) (term_dvd ht') (pos t hs) h₂
  have h₆ := Nat.le_of_dvd (show 0<U+1-V by omega)
    ((Nat.modEq_iff_dvd' (by omega : V≤U+1)).mp h₁)
  rw [Nat.add_sub_add_right]
  exact reverse_gap hx he h₅ (by omega) h₄

end A211384Direct20
#print axioms A211384Direct20.force_gap
#print axioms A211384Direct20.back_gap
