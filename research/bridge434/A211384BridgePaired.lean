import A211384BridgeCrossed

/-!
# A large low-multiplicity product at one of two prime squares

For sufficiently large primes p and q satisfying the crossed divisibility
conditions, if both squares are unit steps then one of them has a power-sized
product of new primes with multiplicity at most five. This includes p=2q−1.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 30000

def large_five (p : ℕ) : Prop :=
  a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000

theorem early_five :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      large_five p ∨ ∃ H : ℕ, Early p H ∧ a (p^2-1)=(a p-1)*(a p*H+1) := by
  filter_upwards [distribution,early,eventually_ge_atTop 3] with p hd he hp₀ hp hu
  by_cases hm : large_five p
  · exact .inl hm
  have h₁ : ¬ a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 1000 :=
    fun h => hm (h.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide : 1000≤20000)))
  obtain ⟨H,_,_,_,_,ha,hb,_⟩ := (hd hp hu).2.2.resolve_left h₁
  have h₂ := OMA.A211384.prime_increment p hp₀ hp
  exact .inr ⟨H,(he hp hu H ha).resolve_left hm,by rwa [show a p-1=a (p-1) by omega]⟩

theorem crossed_five :
    ∃ n : ℕ, ∀ p q : ℕ, n≤p → n≤q → p.Prime → q.Prime →
      a (p^2)=a (p^2-1)+1 → a (q^2)=a (q^2-1)+1 →
      (a q*a (p-1))^81 ≤ ((a q).gcd (a (p^2-1)) * (a (p-1)).gcd (a (q^2-1)))^100 →
      large_five p ∨ large_five q := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 early_five
  refine ⟨n+3,?_⟩
  intro p q hp₀ hq₀ hp hq hu hv h
  rcases hn p (by omega) hp hu with h₁|⟨H,h₁,hb⟩
  · exact .inl h₁
  rcases hn q (by omega) hq hv with h₂|⟨J,h₂,hc⟩
  · exact .inr h₂
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq
  have hs := A211384ABC.pos q hq.pos
  have ht := A211384ABC.pos (p-1) (by omega)
  have h₃ := h₁.crossed h₂ he hb hc (Nat.gcd_pos_of_pos_left (a (p^2-1)) hs)
    (Nat.gcd_pos_of_pos_left (a (q^2-1)) ht) (Nat.gcd_dvd_left ..)
    (by rw [show a p-1=a (p-1) by omega]; exact Nat.gcd_dvd_left ..)
    (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..) hx
  rw [show a p-1=a (p-1) by omega] at h₃
  exact (h₃.not_ge h).elim

theorem double_five :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ p : ℕ, p.Prime → p+1=2*q →
      a (p^2)=a (p^2-1)+1 → a (q^2)=a (q^2-1)+1 →
      large_five p ∨ large_five q := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 early_five
  filter_upwards [eventually_ge_atTop (n+3)] with q hq₀ hq p hp hpq hu hv
  rcases hn p (by omega) hp hu with h₁|⟨H,h₁,hb⟩
  · exact .inl h₁
  rcases hn q (by omega) hq hv with h₂|⟨J,h₂,hc⟩
  · exact .inr h₂
  exact (h₁.no_double h₂ hp hq (by omega) hpq hb hc).elim

#print axioms crossed_five
#print axioms double_five

end A211384Bridge
