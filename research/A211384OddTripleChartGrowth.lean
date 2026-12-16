import A211384OddTripleChartLoss

/-!
# Growth at the gap of a chart forces an earlier decrease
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


namespace Certificate

theorem cross_blocked (h : Base 2 q r B) (hi : 0< i) (hn : n≤6) (hm : m≤15)
    (hg : (4*pair 2 q)^6*B^15*a i < a j) :
    W i + n*price 2 q r + m*tax B < W j := by
  have hc : 0<4*part 2 q r := Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (2*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))
  have hk : 0<pair 2 q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq h.hp h.hq]
    exact pos _ (Nat.mul_pos h.hp.pos h.hq.pos) : 0<M (2*q)*pair 2 q)
  have ht : 0 < shared 2 q r :=
    Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos 2))
  have hp₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd h.hp h.hq r))) 6
  have hu := Nat.mul_le_mul_right (B^(15)) hp₀
  have hv := (Nat.mul_le_mul_right (a (i)) hu).trans_lt hg
  have hb₀ := Nat.pow_pos h.hb (n:=15)
  have hc₀ := Nat.pow_pos hc (n:=6)
  have h₀ := pos i hi
  have hw := Real.log_lt_log (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hc₀ hb₀) h₀ :
      (0:ℝ)<(((4*part 2 q r)^6*B^(15)*a (i):ℕ):ℝ))
    (by exact_mod_cast hv : (((4*part 2 q r)^6*B^(15)*a (i):ℕ):ℝ) <
      (a (j) : ℝ))
  rw [logmul (Nat.mul_pos hc₀ hb₀) h₀,logmul hc₀ hb₀,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow] at hw
  have hs := Real.log_nonneg (by exact_mod_cast ht : 1≤(shared 2 q r:ℝ))
  unfold tax W price
  push_cast at hw ⊢
  have ht := Real.log_nonneg (by exact_mod_cast hc : 1≤(4*part 2 q r:ℝ))
  have hb := Real.log_nonneg (by exact_mod_cast h.hb : 1≤(B:ℝ))
  have hv := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ)≤6) ht
  have hu := mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ)≤15) hb
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs
  linarith only [hw,hs,ht,hb,hv,hu,hh]



def growth (q r B : ℕ) :=
  ∀ i j, r≤3*i → 2849*i≤1424*j → (4*pair 2 q)^6*B^15*a i < a j

theorem bad_row {c : Chart} (h : Base 2 q r B)
    (hc : valid q c) (hd : span r d) (hg : growth q r B) :
    ∃ u∈c.rows, u.dip B d := by
  have hr := h.hr.pos
  obtain ⟨hd₀,hd₁⟩ := hd
  have hd' : 0<d := by omega
  have hk := hc.2.2.1
  have hk' := hc.2.2.2.1
  have h₀ := hg (c.gap*d) ((2*c.gap+1)*d)
    (by have := Nat.mul_le_mul_right d hk;omega)
    (by nlinarith only [Nat.mul_le_mul_right d hk'])
  have h₁ := cross_blocked h (Nat.mul_pos (by omega) hd') hc.1 hc.2.1 h₀
  by_contra! hn
  exact (not_lt_of_ge (add_chart h hc ⟨hd₀,hd₁⟩ hn)) h₁

end Certificate
end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Certificate.bad_row
