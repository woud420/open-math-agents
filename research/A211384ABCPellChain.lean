import A211384ABCPellScale
import A211384ABCPellDeep

/-!
# Simple primes or a bounded list of depths

Fix polynomial growth for the square multiplier H and any descent
length n. Eventually, when p=2q−1 and both p and q are prime, the
descent either gives the small half-index bound, stops within the
first ten steps, or supplies many fresh simple primes. The
number of exceptional initial steps is independent of n.
-/

namespace A211384ABC
open A211384BoxHalf Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1900000

theorem chain_short_list (D n : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p-1) = K*a (q-1) → a (p+1) = L*a q → 2 ≤ H → H ≤ p^D →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^(n+1) < H^(n+1)*K^(n+2) ∨
      (∃ P m : ℕ, 3 ≤ m ∧ m ≤ 12 ∧ m ≤ n+2 ∧
        (200*H)^(100*m)<P ∧ StoppingOrbit (a q) K L H P m ∧
        ChainRoot (a q) K L H (min 10 n)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 123 := by
  filter_upwards [eventual_chain D n,orbit_threshold D n,eventually_ge_atTop 5]
    with p h₀ h₁ hp₀ q K L H hq hq' hp hK hL hh hh' ha hb
  by_cases hs : (a q)^(n+1) < H^(n+1)*K^(n+2)
  · exact .inl hs
  have h₂ := (h₀ q K L H hq hq' hp hK hL hh hh' hb).resolve_left hs
  have hk : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  obtain ⟨P,m,_,hm,hm',hr,hshort⟩ := stopping_orbit hh h₂
  obtain ⟨hP,ht⟩ := h₁ q K L H P m hq hk hh hh' hm' hr (le_of_not_gt hs)
  by_cases hd : m ≤ 12
  · exact .inr (.inl ⟨P,m,hm,hd,hm',hP,hr,hshort _ (min_le_right ..) (by omega)⟩)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq'
  have hk' : a (p-1)=K*(a q-1) := by rw [he,Nat.add_sub_cancel,hK]
  exact .inr (.inr (split_orbit hh (pos _ (by omega)) hx hk' ha hb hr (by omega) hP ht (by omega)))

theorem chain_pairs (D n : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H : ℕ, p+1=2*q → q.Prime → p.Prime → 2 ≤ H → H ≤ p^D →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      let L := a (p+1)/a q
      (a q)^(n+1) < H^(n+1)*K^(n+2) ∨
      (∃ P m : ℕ, 3 ≤ m ∧ m ≤ 12 ∧ m ≤ n+2 ∧
        (200*H)^(100*m)<P ∧ StoppingOrbit (a q) K L H P m ∧
        ChainRoot (a q) K L H (min 10 n)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 123 := by
  filter_upwards [chain_short_list D n] with p h q H hq hq' hp hh hh' ha hb K L
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hl : a (p+1)=L*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hq]; exact dvd_mul_left ..)
    rw [mul_comm L,Nat.mul_div_cancel' h₀]
  exact h q K L H hq hq' hp hk hl hh hh' ha hb

end A211384ABC

#print axioms A211384ABC.chain_pairs
