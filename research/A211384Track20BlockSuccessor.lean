import A211384Track20ShortPair

/-!
# A signed power obstruction for the successor of the prime index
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
variable {e : ℕ}

theorem block_successor (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) :
    let D := a (p+1)-a p
    let t := k/e
    2≤D ∧ 2≤t ∧ a (p+1)∣a p*((a p)^t-1) ∧
      (Even t → a (p+1)∣D*(D^t-1)) ∧ (Odd t → a (p+1)∣D*(D^t+1)) := by
  intro D t
  have hp₀ := (scale_floor hu hp hi).1
  have hh := increasing (show p<p+1 by omega)
  have hh' := hp.eq_two_or_odd
  have h₀ := odd_prime_mod hp (by omega)
  have h₁ : 3∣a (p+1) := term_dvd (by omega : 2∣p+1)
  have hd : 2≤D := by unfold D;omega
  have h₂ : a p+D=a (p+1) := by unfold D;omega
  obtain ⟨he,ho,he',hk,_⟩ := common_test hu hp hi hr hs ha (one_dvd _) (one_dvd _)
  have ht : 2≤t := (Nat.le_div_iff_mul_le he).mpr he'.le
  have h₃ := square_jump hp (by omega) hr (by rwa [←hi]) hk he ho ha
  have h₄ : a (p+1)∣r^(k%e)*((a p)^t-1) := by
    have h₅ : p+1∣p^2-1 := by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..
    unfold t
    rw [ha,Nat.mul_sub,mul_one,←pow_mul,←pow_add,Nat.mod_add_div,←hs,hi,h₃,Nat.add_sub_cancel]
    exact term_dvd h₅
  have h₆ : a (p+1)∣a p*((a p)^t-1) := h₄.trans
    (Nat.mul_dvd_mul_right (by rw [ha];exact pow_dvd_pow _ (Nat.mod_lt k he).le) _)
  have h₇ : (a p : ZMod (a (p+1))) = -(D : ZMod (a (p+1))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,h₂]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have h₈ := (ZMod.natCast_eq_zero_iff ..).mpr h₆
  have h₉ : 1≤(a p)^t := Nat.pow_pos (pos _ hp.pos)
  have h₁₀ : 1≤D^t := Nat.pow_pos (by omega)
  rw [Nat.cast_mul,Nat.cast_sub h₉,Nat.cast_one,Nat.cast_pow,h₇,neg_mul,neg_eq_zero] at h₈
  refine ⟨hd,ht,h₆,?_,?_⟩
  · intro ht'
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_sub h₁₀,Nat.cast_one,Nat.cast_pow]
    rwa [ht'.neg_pow] at h₈
  intro ht'
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  rw [ht'.neg_pow,←neg_add',mul_neg,neg_eq_zero] at h₈
  exact h₈

end A211384Track20
#print axioms A211384Track20.block_successor
