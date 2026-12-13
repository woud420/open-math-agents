import A211384SixthPowerGap
import A211384BridgeEarly

/-!
# Separation of exceptional sequence terms

Both indices may be arbitrary primes above the fixed thresholds.
Either their multipliers differ by more than H^(19/20), or their
sequence values differ by more than H^(39/20), where H is the
smaller multiplier.
-/

namespace A211384Bridge
open A211384ABC OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem Early.power_gap {p q H J : ℕ} (hp : Early p H) (hq : Early q J)
    (hj : H≤J) (hl : 10000*L 2≤L H) :
    p=q ∨ H^19 < (J-H)^20 ∨ H^39 < (Nat.dist (a p) (a q))^20 := by
  rcases eq_or_lt_of_le hj with h|h
  · subst J
    exact .inl (hp.unique hq)
  obtain ⟨_,_,_,_,_,s⟩ := hp.twist
  obtain ⟨_,_,_,_,_,t⟩ := hq.twist
  exact .inr (s.power_gap t h hl hp.tall hp.lower hp.upper)

theorem Early.separate {p q H J : ℕ} (hp : Early p H) (hq : Early q J)
    (hpq : p<q) (hl : 10000*L 2≤L (min H J)) :
    (min H J)^19 < (Nat.dist H J)^20 ∨ (min H J)^39 < (a q-a p)^20 := by
  rcases le_total H J with h|h
  · rw [min_eq_left h] at hl ⊢
    have h₀ := (hp.power_gap hq h hl).resolve_left hpq.ne
    rwa [Nat.dist_eq_sub_of_le h,←Nat.dist_eq_sub_of_le (increasing hpq).le]
  rw [min_eq_right h] at hl ⊢
  have h₀ := (hq.power_gap hp h hl).resolve_left hpq.ne'
  rwa [Nat.dist_eq_sub_of_le_right h,←Nat.dist_eq_sub_of_le_right (increasing hpq).le]

#print axioms Early.separate

end A211384Bridge
