import A211384OddTripleCrossings

/-!
# An obstruction to crossing five slots at once
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset


theorem Base.blocked (h : Base 2 q r B)
    (hg : (4*pair 2 q)^5*B^(5*Nat.log 3 (2*q)+7)*a (2*r) < a (65*r/16)) :
    5*upper q r B + 7*tax B + W (2*r) < W (65*r/16) := by
  have hc : 0<4*part 2 q r := Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (2*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))
  have hk : 0<pair 2 q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq h.hp h.hq]
    exact pos _ (Nat.mul_pos h.hp.pos h.hq.pos) : 0<M (2*q)*pair 2 q)
  have ht : 0 < shared 2 q r :=
    Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos 2))
  have hp₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd h.hp h.hq r))) 5
  have hu := Nat.mul_le_mul_right (B^(5*Nat.log 3 (2*q)+7)) hp₀
  have hv := (Nat.mul_le_mul_right (a (2*r)) hu).trans_lt hg
  have hb₀ := Nat.pow_pos h.hb (n:=5*Nat.log 3 (2*q)+7)
  have hc₀ := Nat.pow_pos hc (n:=5)
  have h₀ := pos _ (Nat.mul_pos (by decide : 0<2) h.hr.pos)
  have hw := Real.log_lt_log (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hc₀ hb₀) h₀ :
      (0:ℝ)<(((4*part 2 q r)^5*B^(5*Nat.log 3 (2*q)+7)*a (2*r):ℕ):ℝ))
    (by exact_mod_cast hv : (((4*part 2 q r)^5*B^(5*Nat.log 3 (2*q)+7)*a (2*r):ℕ):ℝ) <
      (a (65*r/16) : ℝ))
  rw [logmul (Nat.mul_pos hc₀ hb₀) h₀,logmul hc₀ hb₀,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow] at hw
  have hs := Real.log_nonneg (by exact_mod_cast ht : 1≤(shared 2 q r:ℝ))
  unfold upper tax W price
  push_cast at hw ⊢
  linarith only [hw,hs]


theorem Base.at_each (h : Base 2 q r B) (hq : wide q)
    (hg : (4*pair 2 q)^5*B^(5*Nat.log 3 (2*q)+7)*a (2*r) < a (65*r/16)) :
    ∃ S : Finset Entry, S.card≤5*Nat.log 3 (2*q)+6 ∧
      ∀ d, span r d → ∃ u∈S, u.valid q ∧ u.dip B d := by
  obtain ⟨S,hs,hv,hu⟩ := h.slots hq
  refine ⟨S,hs,?_⟩
  intro d hd
  by_contra! he
  obtain ⟨ha,hb⟩ := hu d hd (fun u hu => he u hu (hv u hu))
  linarith only [crossing h.hr.pos h.hb hd ha hb,h.blocked hg]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.blocked
#print axioms A211384OddTriple.Weighted.Base.at_each
