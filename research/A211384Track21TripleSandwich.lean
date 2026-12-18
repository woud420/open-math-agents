import A211384Track21TripleBand
import A211384Track21TripleTransfer

/-!
# Earlier divisors force a jump at arbitrary bases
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


theorem First.at_predecessor (h : First p q z)
    (ht : 1<t) (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t*a (q*z-1) < mult p (q*z)*a (q*z) := by
  have hp := h.hp.pos
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have h₀ := mono_product h.prior hp ht hm ho
    (by rw [mul_assoc,mul_assoc,hh];exact Nat.mul_lt_mul_of_pos_left (by omega) hp)
  rw [hh] at h₀
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₀)
  rw [←mult_eq,←mult_eq]
  exact increasing (Nat.mul_lt_mul_of_pos_left (by omega : q*z-1<q*z) hp)

theorem First.at_predecessor_jump (h : First p q z)
    (ht : 1<t) (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hf : k*mult p (q*z) ≤ mult p t) :
    k*a (q*z-1)<a (q*z) := by
  have h₀ := (Nat.mul_le_mul_right _ hf).trans_lt (h.at_predecessor ht hh ho)
  rw [mul_comm k,mul_assoc] at h₀
  exact Nat.lt_of_mul_lt_mul_left h₀

theorem First.at_predecessor_reset (h : First p q z)
    (ht : 1<t) (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hf : 2*mult p (q*z) ≤ mult p t) :
    a (q*z)=M (q*z) := by
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hs := h.at_predecessor_jump ht hh ho hf
  apply (A211384Prong.low_multiplier (by omega : 3≤q*z) (by omega)).resolve_right
  have := greedy (q*z) (by omega)
  omega

theorem First.triple_floor_divisor (h : First p q z) (hq : 3≤q) (hl : 5007974400≤p*z)
    (ha : 3*z≤t) (hb : t≤5000000) :
    a (p*z)< mult p t := by
  have hn : 3*(p*z)≤p*q*z := by
    rw [←mul_assoc,mul_comm 3 p]
    exact Nat.mul_le_mul_right z (Nat.mul_le_mul_left p hq)
  have hx := ((increasing.monotone hb).trans cap_five_million).trans_lt
    (high_three_far h.prior hn hl)
  have h₀ := Nat.mul_lt_mul_of_pos_right hx (pos _ (by omega : 0<p*z))
  rw [←mult_eq,mul_left_comm] at h₀
  have h₁ := h₀.trans_le (increasing.monotone (Nat.mul_le_mul_left p ha))
  rw [mult_eq p t,mul_comm (a t)] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem First.triple_floor_jump (h : First p q z) (hq : 3≤q) (hl : 5007974400≤p*z)
    (ha : 3*z≤t) (hb : t≤5000000) (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    a z*a (q*z-1)<a (q*z) ∧ a (q*z)=M (q*z) ∧
    ∀ d : ℕ, d∣q*z → d<q*z → mult (q*z/d) d>a z := by
  have hz := h.hz
  have hf := h.triple_floor_divisor hq hl ha hb
  rw [mult_eq] at hf
  have ht : 1<t := by omega
  have hr := h.at_predecessor_jump ht hh ho
    ((Nat.mul_le_mul_left (a z) h.hd.le).trans ((mul_comm ..).trans_le hf.le))
  have hy := (increasing.id_le z)
  refine ⟨hr,h.at_predecessor_reset ht hh ho ((Nat.mul_le_mul
    (hz.trans_le hy : 2≤a z) h.hd.le).trans ((mul_comm ..).trans_le hf.le)),?_⟩
  intro d hd hd'
  have h₀ := (Nat.mul_le_mul_left (a z) (increasing.monotone
    (show d≤q*z-1 by omega))).trans_lt hr
  have he : a (q*z)=mult (q*z/d) d*a d := by rw [←mult_eq,Nat.div_mul_cancel hd]
  rw [he] at h₀
  exact Nat.lt_of_mul_lt_mul_right h₀

end A211384Track20
#print axioms A211384Track20.First.at_predecessor
#print axioms A211384Track20.First.at_predecessor_jump
#print axioms A211384Track20.First.at_predecessor_reset
#print axioms A211384Track20.First.triple_floor_divisor
#print axioms A211384Track20.First.triple_floor_jump
