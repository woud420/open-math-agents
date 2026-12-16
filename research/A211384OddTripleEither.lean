import A211384OddTripleBinary

/-!
# Positive density on an interval or at a fixed binary multiple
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

theorem Base.fails (h : Base 2 q r B)
    (hg : (4*pair 2 q)^2*B^(2*(1+Nat.log 3 q))*a (10*r) < a (411*r/20)) :
    2*price 2 q r + 2*(1+(Nat.log 3 q : ℝ))*tax B + W (10*r) < W (411*r/20) := by
  have hc : 0<4*part 2 q r := Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (2*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))
  have hk : 0<pair 2 q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq h.hp h.hq]
    exact pos _ (Nat.mul_pos h.hp.pos h.hq.pos) : 0<M (2*q)*pair 2 q)
  have ht : 0 < shared 2 q r :=
    Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos 2))
  have hp₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd h.hp h.hq r))) 2
  have hu := Nat.mul_le_mul_right (B^(2*(1+Nat.log 3 q))) hp₀
  have hv := (Nat.mul_le_mul_right (a (10*r)) hu).trans_lt hg
  have hb₀ := Nat.pow_pos h.hb (n:=2*(1+Nat.log 3 q))
  have hc₀ := Nat.pow_pos hc (n:=2)
  have h₀ := pos _ (Nat.mul_pos (by decide : 0<10) h.hr.pos)
  have hw := Real.log_lt_log (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hc₀ hb₀) h₀ :
      (0:ℝ)<(((4*part 2 q r)^2*B^(2*(1+Nat.log 3 q))*a (10*r):ℕ):ℝ))
    (by exact_mod_cast hv : (((4*part 2 q r)^2*B^(2*(1+Nat.log 3 q))*a (10*r):ℕ):ℝ) <
      (a (411*r/20) : ℝ))
  rw [logmul (Nat.mul_pos hc₀ hb₀) h₀,logmul hc₀ hb₀,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow] at hw
  have hs := Real.log_nonneg (by exact_mod_cast ht : 1≤(shared 2 q r:ℝ))
  unfold tax W price
  push_cast at hw ⊢
  linarith only [hw,hs]

theorem Base.binary (h : Base 2 q r B) (hq : usable q)
    (hg : (4*pair 2 q)^2*B^(2*(1+Nat.log 3 q))*a (10*r) < a (411*r/20))
    (ha : mult 2 r ≤ B*mult 2 (5*r)) (hb : mult 2 r ≤ B*mult 2 (7*r)) :
    ∃ (l : ℕ) (S : Finset Entry), (l=5 ∨ l=7) ∧ S.card≤Nat.log 3 q ∧
      ∀ d, Slice l r d → 0<d → ∃ u∈S, u.sound (3*q) ∧ u.s=3 ∧
        u.s*u.t*u.w*d<2*(2*q*r) ∧ u.dip B d := by
  obtain ⟨S,hS,hs⟩ := h.stripe hq (.inl rfl) ha
  obtain ⟨T,hT,ht⟩ := h.stripe hq (.inr rfl) hb
  by_contra! he
  obtain ⟨d,hd,hd',hn⟩ := he 5 S (.inl rfl) hS
  obtain ⟨v,hv,hv',hm⟩ := he 7 T (.inr rfl) hT
  obtain ⟨h₁,h₂⟩ := hs d hd hd'
  obtain ⟨h₃,h₄⟩ := ht v hv hv'
  have h₅ := h₂ (fun u hu => hn u hu (h₁ u hu).1 (h₁ u hu).2.1 (h₁ u hu).2.2)
  have h₆ := h₄ (fun u hu => hm u hu (h₃ u hu).1 (h₃ u hu).2.1 (h₃ u hu).2.2)
  unfold Slice at hd hv
  have hr := h.hr.pos
  have h₇ := W_mono (by omega : 0<411*r/20) (by omega : 411*r/20≤3*v)
  have h₈ := W_mono (by omega : 0<2*(7*r)) (by omega : 2*(7*r)≤3*d)
  rw [←mul_assoc 2 5] at h₅
  norm_num only [Nat.reduceMul] at h₅
  linarith only [h₅,h₆,h₇,h₈,h.fails hg]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.binary
