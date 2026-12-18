import A211384Track21TripleSandwich
import A211384DropCarry

/-!
# A large preceding quotient requires several independent prime deletions
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem reset_cover (hq : q.Prime) (hr : r.Prime) (hx : 0<x)
    (he : a (q*(r*x))=M (q*(r*x)))
    (hc : ∀ s ∈ (q*(r*x)).primeFactors, s≠q → s≠r → a (q*(r*x)/s)∣B) :
    upperG q r x∣B := by
  have hn := Nat.mul_pos hq.pos (Nat.mul_pos hr.pos hx)
  have hd : a (q*(r*x))∣pairBase q r x*B := by
    rw [he]
    apply A211384Drop.from_cofactors hn
    intro s hs
    by_cases hq' : s=q
    · subst s
      rw [Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_right ..) _
    by_cases hr' : s=r
    · subst s
      rw [mul_left_comm q r,Nat.mul_div_cancel_left _ hr.pos]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left ..) _
    exact dvd_mul_of_dvd_right (hc s hs hq' hr') _
  rw [←mul_assoc q,←upperG_eq hq.pos hr.pos hx,mul_comm (upperG ..)] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (pairBase_pos hq.pos hr.pos hx) hd

theorem reset_lower (hq : q.Prime) (hr : r.Prime) (hx : 0<x)
    (hl : a (r*x)*a (q*(r*x)-1)<a (q*(r*x))) :
    factorG q r x*a x<upperG q r x := by
  have h₀ : q*x<q*(r*x) := Nat.mul_lt_mul_of_pos_left
    (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hx) hq.pos
  have h₁ := (Nat.mul_le_mul_left _ (increasing.monotone
    (show q*x≤q*(r*x)-1 by omega))).trans_lt hl
  rw [mul_comm (a (r*x)),←pairBase_product,←mul_assoc q r,←upperG_eq hq.pos hr.pos hx] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem First.triple_cover (h : First p q (r*x)) (hq : 3≤q) (hr : r.Prime)
    (hl : 5007974400≤p*(r*x)) (ha : 3*(r*x)≤t) (hb : t≤5000000)
    (hh : m*t=q*(r*x)-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hB : 0<B) (hc : ∀ s ∈ (q*(r*x)).primeFactors, s≠q → s≠r → a (q*(r*x)/s)∣B) :
    factorG q r x*a x<B := by
  obtain ⟨hf,he,_⟩ := h.triple_floor_jump hq hl ha hb hh ho
  have hx := Nat.pos_of_mul_pos_left (lt_trans Nat.zero_lt_one h.hz)
  exact (reset_lower h.hq hr hx hf).trans_le
    (Nat.le_of_dvd hB (reset_cover h.hq hr hx he hc))

theorem First.triple_third (h : First p q (r*x)) (hq : 3≤q) (hr : r.Prime)
    (hl : 5007974400≤p*(r*x)) (ha : 3*(r*x)≤t) (hb : t≤5000000)
    (hh : m*t=q*(r*x)-1) (ho : ¬2∣p ∨ ¬2∣m) :
    ∃ s ∈ (q*(r*x)).primeFactors, s≠q ∧ s≠r := by
  have hx := Nat.pos_of_mul_pos_left (lt_trans Nat.zero_lt_one h.hz)
  by_contra! hf
  exact (h.triple_cover hq hr hl ha hb hh ho Nat.one_pos
    (by intro s hs hs' hs'';exact False.elim (hs'' (hf s hs hs')))).not_ge
    (Nat.mul_pos (pair_gcd_pos h.hq.pos hr.pos hx) (pos _ hx))

end A211384Track20
#print axioms A211384Track20.reset_cover
#print axioms A211384Track20.reset_lower
#print axioms A211384Track20.First.triple_cover
#print axioms A211384Track20.First.triple_third
