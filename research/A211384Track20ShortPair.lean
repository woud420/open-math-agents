import A211384Track20ShortBinary

/-!
# An unconditional upper bound for the odd part of the earlier quotient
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

theorem short_pair (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    let b := missing B (2^j)
    b<Y ∧ b∣2^e+1 ∧ b.Coprime 2 ∧
      a (p+1)∣2^j*((2^e-1)*b) := by
  intro Y B j b
  obtain ⟨hp₀,hB⟩ := scale_floor hu hp hi
  obtain ⟨h₃,h₄⟩ := scale_two hu hp hi hs ha
  obtain ⟨he,_,_,_,_⟩ := common_test hu hp hi Nat.prime_two hs ha (one_dvd _) (one_dvd _)
  have hH := one_lt_pow₀ (by decide : 1<(2:ℕ)) he.ne'
  have h₅ := Nat.dvd_gcd h₃ h₄
  have h₆ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right B
    (Nat.pow_pos (by decide : 0<2) : 0<2^j)) h₅
  have h₇ : B.gcd (2^j)*b=B := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₈ : b<Y := by
    by_cases hb : 2*Y≤B
    · exact ((short_control hu hp hi Nat.prime_two hs ha ht
        (coprime_drop hu hp hi hs ha (b:=1) ht).2).2 hb).2.2.2
    have := Nat.mul_le_mul_right b h₆
    omega
  obtain ⟨b',_,_,hz,_,hb⟩ := block_data hu hp hi Nat.prime_two hs ha (j:=j) rfl
  have h₉ : B=b' := by
    unfold B
    rw [hz,show a (p-1)=2^e-1 by rw [←ha,OMA.A211384.prime_increment p (by omega) hp,
      Nat.add_sub_cancel],Nat.mul_div_cancel_left _ (by omega)]
  rw [ht,show series (2^e) 2=2^e+1 by simp [series,sum_range_succ,add_comm],←h₉] at hb
  have h₁₀ : b∣2^e+1 := (lift_iff (by change p+1≤2*B at hB;omega : 0<B)).mp
    (by rw [←hb];exact dvd_mul_left ..)
  have h₁₁ : 2∣2^e := dvd_pow_self 2 he.ne'
  refine ⟨h₈,h₁₀,(Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => by have := h.trans h₁₀;omega)).symm,?_⟩
  have h₁₂ := term_dvd (shifted_half hp (by omega) hi).2
  rw [hz,←h₉] at h₁₂
  apply h₁₂.trans
  rw [mul_left_comm,←h₇]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _)

end A211384Track20
#print axioms A211384Track20.short_pair
