import A211384Track20WidthCut

/-!
# Two size constraints for any aligned step
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

theorem aligned_size (h : Aligned n p q l V) :
    a (n-1)<a (q-1)^2 ∧ a (q-1)<2*a (p-1) := by
  have hp := h.odd
  have ho := h.order
  have hg := h.grid_gap.1
  have h₀ := OMA.A211384.prime_increment _ hp h.left
  have h₁ := OMA.A211384.prime_increment _ (by omega : 3≤q) h.right
  have hv := h.limits.2.1.trans (mult_lower h.right.pos l)
  rw [h.quotients.2.1] at hv
  have ha := increasing (show p<q-1 by omega)
  have hb := h.width.2
  have hc := Nat.mul_le_mul_right (a q-a p) hv
  rw [h.width.1] at hc
  have hd := Nat.mul_le_mul_left (a (q-1)) (show V+1≤a (q-1) by omega)
  rw [mul_add,mul_one] at hd
  rw [h.prior,h₁,add_mul,one_mul,sq]
  omega

/-- A short list of divisors suffices for a lower bound beyond the table. -/
def jointRead : List ℕ → ℕ
  | [] => 1
  | x::xs => (readTerm x).lcm (jointRead xs)

theorem jointRead_dvd {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<jointRead xs) : jointRead xs ∣ a m := by
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    rw [jointRead] at hb ⊢
    have hx : readTerm x≠0 := by intro h; rw [h,Nat.lcm_zero_left] at hb; omega
    have hx' : 0<jointRead xs := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.lcm_zero_right] at hb
      omega
    obtain ⟨h₁,h₂,h₃⟩ := hc x (by simp)
    rw [readTerm_eq h₁ h₂ hx]
    exact Nat.lcm_dvd (term_dvd h₃) (ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hx')

theorem joint_square {xs : List ℕ}
    (hu : 0<u ∧ u≤5000000) (hm : 0< m)
    (hc : ∀ i ∈ xs, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ readTerm u^2<jointRead xs) :
    a u^2 < a m := by
  rw [←readTerm_eq hu.1 hu.2 hb.1.ne']
  exact hb.2.trans_le (Nat.le_of_dvd (pos _ hm)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2)))

theorem aligned_small (h : Aligned n p q l V) (hu : q-1≤u)
    (hc : a u^2 < a m) : l*q< m := by
  have hh := (aligned_size h).1.trans_le (Nat.pow_le_pow_left (increasing.monotone hu) 2)
  rw [←h.second]
  exact increasing.lt_iff_lt.mp (hh.trans hc)

end A211384Track20
#print axioms A211384Track20.aligned_size
#print axioms A211384Track20.jointRead_dvd
#print axioms A211384Track20.joint_square
#print axioms A211384Track20.aligned_small
