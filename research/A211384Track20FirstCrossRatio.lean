import A211384Track20FirstCrossShape

/-!
# The cost of a binary crossing at twice a prime times a power of two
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

theorem CrossLast.ratio (hc : CrossLast 2 q z 1 d)
    (hr : r.Prime) (he : d=2^(i+1)*r) :
    factorG 2 r (2^i)*M d=mult 2 (2^i)*a (d/2) ∧
      factorG 2 r (2^i)*mult 2 (d/2)< mult 2 z*mult 2 (2^i) ∧
      mult 4 (d/2)<(mult 2 z)^2*mult 2 (2^i) := by
  have ht : d=2*(r*2^i) := by rw [he,pow_succ'];ring
  have ht' : d/2=r*2^i := by omega
  have hv : 2*(d/2)=d := by omega
  have hd := hc.size
  have hz := hc.source.hz
  have hu := (hc.cost.trans (Nat.mul_le_mul_left _ (greedy d hd)))
  have hw : a d< mult 2 z*M d := by omega
  have h₀ : TwoBases 2 r (2^i) := by
    refine ⟨Nat.prime_two,hr,by positivity,?_⟩
    intro s hs h₂
    exact .inl ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h₂))
  have h₁ : factorG 2 r (2^i)*M d=mult 2 (2^i)*a (d/2) := by
    rw [ht',ht,←mul_assoc,h₀.exact_lcm,mult_eq 2 (2^i),mult_eq r (2^i),
      Nat.lcm_mul_right,←mul_assoc,factorG,Nat.gcd_mul_lcm,mul_assoc]
  have h₂ : 0<factorG 2 r (2^i) := Nat.gcd_pos_of_pos_left _
    (Nat.zero_lt_two.trans_le (mult_lower (by positivity) 2))
  have h₃ := Nat.mul_lt_mul_of_pos_left hw h₂
  rw [mul_left_comm _ (mult 2 z),h₁,←mul_assoc (mult 2 z),show a d=mult 2 (d/2)*a (d/2) by rw [←mult_eq,hv],
    ←mul_assoc] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₃
  have h₅ := (Nat.le_mul_of_pos_left (mult 2 (d/2)) h₂).trans_lt h₄
  have h₆ := Nat.mul_lt_mul_of_pos_left h₅
    (Nat.zero_lt_two.trans_le (mult_lower (by omega : 0<z) 2))
  have h₇ := (Nat.mul_le_mul_right (mult 2 (d/2)) hc.low.le).trans_lt h₆
  have h₈ : mult 4 (d/2)=mult 2 d*mult 2 (d/2) := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d/2))
    rw [mul_assoc,←mult_eq 2 (d/2),hv,←mult_eq 2 d,←mult_eq 4 (d/2),show 4=2*2 by decide,mul_assoc,hv]
  rw [←h₈,←mul_assoc,←sq] at h₇
  exact ⟨h₁,h₄,h₇⟩

end A211384Track20
#print axioms A211384Track20.CrossLast.ratio
