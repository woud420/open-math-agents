import A211384Track21ThreeScale

/-!
# The quotient on the preceding semiprime step and all allowed divisors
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


theorem First.before_cost (h : First p q z) (hz : z.Prime)
    (hc : a (p*z)*a q ≤ a (q*z)) :
    mult p (q*z-1) ≤ mult p (q*z) := by
  have hn := Nat.mul_le_mul h.hq.two_le hz.two_le
  have h₀ := Nat.le_of_dvd (Nat.mul_pos (pos _ h.hq.pos) (pos _ hz.pos))
    ((semi_upper h.hq hz).trans (Nat.lcm_dvd_mul ..))
  have h₁ := Nat.mul_le_mul_left (mult p z) ((greedy _ (by omega : 3≤q*z)).trans h₀)
  rw [mul_comm (a q),←mul_assoc,←mult_eq] at h₁
  have h₂ := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.hd)).trans (h₁.trans hc)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show q*z-1<q*z by omega) h.hp.pos)
  rw [mult_eq p (q*z-1),mult_eq p (q*z)] at h₃
  by_contra! hh
  have h₄ := (Nat.mul_le_mul_right (a (q*z-1)) hh).trans_lt h₃
  rw [Nat.mul_sub] at h₂
  simp only [Nat.succ_mul] at h₂ h₄
  omega

theorem First.three_before (h : First p q z) (hz : z.Prime)
    (hs : p≤944) (hl : 2*p<q) :
    mult p (q*z-1) ≤ mult p (q*z) :=
  h.before_cost hz (h.three_product hs hl)

theorem First.three_divisor (h : First p q z) (hz : z.Prime)
    (hs : p≤944) (hl : 2*p<q) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t≤ mult p (q*z) := by
  have hn := Nat.mul_le_mul h.hq.two_le hz.two_le
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have h₀ := mono_product h.prior h.hp.pos ht hm ho
    (by rw [mul_assoc,mul_assoc,he];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  rw [he] at h₀
  exact h₀.trans (h.three_before hz hs hl)

theorem First.three_interval (h : First p q z) (hz : z.Prime)
    (hs : p≤944) (hl : 2*p<q) (hk : 0<k) (hu : k*z<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) (ho' : ¬2∣p ∨ ¬2∣k) :
    ∃ d, CrossLast p q z k d ∧ d≤t := by
  have ht := h.hz.trans_le (Nat.le_mul_of_pos_left _ hk)
  have hn := Nat.mul_le_mul h.hq.two_le hz.two_le
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have ht' : t<q*z := by have := Nat.le_mul_of_pos_left t hm;omega
  obtain ⟨d,hd⟩ := h.cross_last hk (Nat.lt_of_mul_lt_mul_right (hu.trans ht')) ho'
  exact ⟨d,hd,le_of_not_gt fun hd' =>
    (h.three_divisor hz hs hl (ht.trans hu) he ho).not_gt (h.hd.trans_le (hd.bound t hu.le hd'))⟩

end A211384Track20
#print axioms A211384Track20.First.before_cost
#print axioms A211384Track20.First.three_before
#print axioms A211384Track20.First.three_divisor
#print axioms A211384Track20.First.three_interval
