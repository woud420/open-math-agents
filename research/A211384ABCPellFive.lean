import A211384ABCPellBaseOrbit
import A211384ABCPellInitial
import A211384ABCPellScale

/-!
# A bounded list of stopping depths for polynomial H

For every fixed n and D, eventually at prime pairs p=2q−1 and
2 ≤ H ≤ p^D, either E^(n+1) < H^(n+1) K^(n+2), or one of five
early stopping depths occurs, or the product of the fresh simple
primes of the square pair exceeds a(p²)^(1/145). The first depth
can also be removed for bounded H.
-/

namespace A211384ABC
open A211384BoxHalf Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1800000

theorem five_steps (D n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p-1) = K*a (q-1) → a (p+1) = L*a q → 2 ≤ H → H ≤ p^D →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^(n+1) < H^(n+1)*K^(n+2) ∨
      (∃ P m : ℕ, 3 ≤ m ∧ m ≤ 7 ∧ m ≤ n+2 ∧ (H≤C → 4 ≤ m) ∧
        (200*H)^(100*m)<P ∧ ShortOrbit (a q) K L H P m ∧
        ChainRoot (a q) K L H (min 5 n)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (initial_bounded C)
  filter_upwards [eventual_chain D n,orbit_threshold D n,eventually_ge_atTop 5,
    eventually_ge_atTop (2*N)]
    with p h₀ h₁ hp₀ hn q K L H hq hq' hp hK hL hh hh' ha hb
  by_cases hs : (a q)^(n+1) < H^(n+1)*K^(n+2)
  · exact .inl hs
  have h₂ := (h₀ q K L H hq hq' hp hK hL hh hh' hb).resolve_left hs
  have hk : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  obtain ⟨P,m,_,hm,hm',hr,hshort⟩ := stopping_orbit hh h₂
  obtain ⟨hP,ht⟩ := h₁ q K L H P m hq hk hh hh' hm' hr (le_of_not_gt hs)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq'
  have hk' : a (p-1)=K*(a q-1) := by rw [he,Nat.add_sub_cancel,hK]
  have hy := pos (p-1) (by omega)
  right
  rcases base_orbit hh hy hx hk' ha hb hr hm hP ht with h|h
  · by_cases hi : H≤C → 4 ≤ m
    · exact .inl ⟨P,m,hm,h.1,hm',hi,hP,h.2,hshort _ (min_le_right ..)
        (by omega)⟩
    have hi : H≤C ∧ m<4 := by omega
    have hj := hN (a q) ((show N≤q by omega).trans (increasing.id_le q))
      H (Finset.mem_Icc.mpr ⟨hh,hi.1⟩) K L _ _ _ _ hy hx hk' ha hb
      (hshort 1 (by omega) (by omega))
    exact .inr (hj.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  exact .inr h

theorem bounded_depth (D n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H : ℕ, p+1=2*q → q.Prime → p.Prime → 2 ≤ H → H ≤ p^D →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      let L := a (p+1)/a q
      (a q)^(n+1) < H^(n+1)*K^(n+2) ∨
      (∃ P m : ℕ, 3 ≤ m ∧ m ≤ 7 ∧ m ≤ n+2 ∧ (H≤C → 4 ≤ m) ∧
        (200*H)^(100*m)<P ∧ ShortOrbit (a q) K L H P m ∧
        ChainRoot (a q) K L H (min 5 n)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  filter_upwards [five_steps D n C] with p h q H hq hq' hp hh hh' ha hb K L
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hl : a (p+1)=L*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hq]; exact dvd_mul_left ..)
    rw [mul_comm L,Nat.mul_div_cancel' h₀]
  exact h q K L H hq hq' hp hk hl hh hh' ha hb

end A211384ABC

#print axioms A211384ABC.bounded_depth
