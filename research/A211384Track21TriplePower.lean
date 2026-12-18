import A211384Track21TripleLarge
import A211384Track21TripleSandwich

/-!
# Preceding divisors when the base is a pure power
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


theorem First.transfer_price (h : First p q z)
    (ht : 1<t) (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hj : a (q*z)-a (q*z-1)≤a z) :
    mult p t*(mult q z-1)< mult p (q*z)*mult q z := by
  have h₀ : (mult q z-1)*a z≤a (q*z-1) := by
    rw [Nat.sub_mul,one_mul,←mult_eq]
    omega
  have h₁ := (Nat.mul_le_mul_left _ h₀).trans_lt (h.at_predecessor ht he ho)
  rw [mult_eq q z,←mul_assoc,←mul_assoc] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem First.transfer_unit (h : First p q z)
    (ht : 1<t) (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hj : a (q*z)-a (q*z-1)≤a z) :
    mult p t < mult p z ∧ (p≤q → mult p t ≤ mult p (q*z)) := by
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have hs := h.swap.window (by omega : q*z-1<q*z) hm ht he.symm ho
    (by have := Nat.le_mul_of_pos_left (a z) (Nat.sub_pos_of_lt h.swap.hd)
        unfold lost
        omega)
  refine ⟨hs,fun hq => ?_⟩
  have h₀ := increasing.monotone (Nat.mul_le_mul_right z hq)
  rw [mult_eq,mult_eq q z] at h₀
  have hv := hs.trans_le (Nat.le_of_mul_le_mul_right h₀
    (pos _ (lt_trans Nat.zero_lt_one h.hz)))
  have h₁ := h.transfer_price ht he ho hj
  rw [Nat.mul_sub,mul_one] at h₁
  by_contra! hh
  have h₂ := Nat.mul_le_mul_right (mult q z) hh
  rw [Nat.succ_mul] at h₂
  omega

theorem First.transfer_power (h : First p q (q^i))
    (ht : 1<t) (he : m*t=q*(q^i)-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t < mult p (q^i) ∧ (p≤q → mult p t ≤ mult p (q*(q^i))) := by
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hb := A211384Prong.power_modulus h.hq i
  rw [pow_succ'] at hb
  exact h.transfer_unit ht he ho ((greedy _ (by omega)).trans hb)

theorem First.power_price (h : First p q (q^i))
    (ht : 1<t) (he : m*t=q*(q^i)-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hk : 0<k) (hu : k*q^i<t) (ho' : ¬2∣p ∨ ¬2∣k) :
    a t+p ≤ mult p (q^i)*(a t-a (k*q^i)) := by
  have hd := (h.transfer_power ht he ho).1
  have hn := Nat.mul_le_mul h.hq.two_le h.hz
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have hl := Nat.le_mul_of_pos_left t hm
  have h₀ := mono_product h.prior h.hp.pos h.hz hk ho'
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  have hj : a (p*(k*q^i))+p≤a (p*t) := by
    have h₁ : StrictMono (fun j : ℕ => a (p*(k*q^i)+j)) := fun _ _ hj =>
      increasing (Nat.add_lt_add_left hj _)
    have h₂ : ∀ j : ℕ, a (p*(k*q^i))+j≤a (p*(k*q^i)+j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (h₁ (Nat.lt_succ_self _)))
    apply (h₂ p).trans
    rw [←Nat.mul_succ]
    exact increasing.monotone (Nat.mul_le_mul_left _ hu)
  have h₁ := Nat.mul_le_mul_right (a (k*q^i)) h₀
  have h₂ := Nat.mul_le_mul_right (a t) (Nat.succ_le_of_lt hd)
  rw [Nat.succ_mul,←mult_eq] at h₂
  rw [←mult_eq] at h₁
  rw [Nat.mul_sub]
  omega

end A211384Track20
#print axioms A211384Track20.First.transfer_price
#print axioms A211384Track20.First.transfer_unit
#print axioms A211384Track20.First.transfer_power
#print axioms A211384Track20.First.power_price
