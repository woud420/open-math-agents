import A211384TriTopReset

/-!
# The first small doubling quotient cannot have a prime reduced numerator
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

open A211384Universal.Budget

variable {p q z : ℕ}

theorem prime_top_cross (h : TwoBases p q z) (hp : 5 ≤ p)
    (hs : 8 ≤ q*z) (hb : (top p q z).Prime)
    (hv : mult 2 (p*q*z)=2) :
    OddCross (q*z) ∨ (OddCross (p*q*z-1) ∧ mult 2 (p*q*z-1) ≤ 3) := by
  have hl : q*z < p*q*z := by
    rw [mul_assoc p q]
    simpa using Nat.mul_lt_mul_of_pos_right h.1.one_lt (show 0<q*z by omega)
  have h₀ := low_double (by omega) hv
  have h₁ := mult_lower (show 0<p*q*z-1 by omega) 2
  by_cases hw : 2 < mult 2 (p*q*z-1)
  · rcases prime_top_drop h hp (by omega) hb hv hw with hd|⟨_,_,hd⟩
    · exact .inl (only_odd (by omega) hd)
    refine .inr ⟨?_,by omega⟩
    by_contra he
    have := odd_floor he (show 8 ≤ p*q*z-1 by omega) le_rfl
    unfold limit at this
    split at this <;> omega
  exact .inr ⟨only_odd (show 7 ≤ p*q*z-1 by omega) (by omega),by omega⟩

theorem prime_top_unaligned (h : TwoBases p q z) (hp : 5 ≤ p)
    (hs : 8 ≤ q*z) (hb : (top p q z).Prime)
    (hv : mult 2 (p*q*z)=2) (hw : 3 < mult 2 (p*q*z-1)) :
    mult 2 (q*z)=2 ∧ OddCross (q*z) ∧
      ∃ t, 8 ≤ t ∧ p*t ≤ p*q*z ∧ mult 2 t=2 ∧ 2 < mult 2 (t-1) := by
  have hl : q*z < p*q*z := by
    rw [mul_assoc p q]
    simpa using Nat.mul_lt_mul_of_pos_right h.1.one_lt (show 0<q*z by omega)
  have hd := (prime_top_drop h hp (by omega) hb hv (by omega)).resolve_right (by omega)
  obtain ⟨t,ht,hu,hw',he⟩ := entry hs hd
  exact ⟨hd,only_odd (by omega) hd,t,ht,by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu,
    (he t le_rfl hu).1,hw'⟩

end A211384Tri
#print axioms A211384Tri.prime_top_cross
#print axioms A211384Tri.prime_top_unaligned
