import A211384Track21CrossLoss

/-!
# Dyadic bases at the first mixed product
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

theorem First.dyadic_top (h : First 2 q (2^i)) : TopBase 2 q (2^i) := by
  refine ⟨h,?_⟩
  intro r t hr he
  have hr' := hr.ho.resolve_left (by simp)
  rw [mul_assoc,mul_assoc] at he
  have ht := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he
  have hd : r∣q*2^i := by rw [←ht];exact dvd_mul_right ..
  have hrq := (hr.hq.dvd_mul.mp hd).resolve_right
    (fun hh => hr' ((Nat.prime_dvd_prime_iff_eq hr.hq Nat.prime_two).mp
      (hr.hq.dvd_of_dvd_pow hh)))
  rw [(Nat.prime_dvd_prime_iff_eq hr.hq h.hq).mp hrq] at ht
  exact (Nat.eq_of_mul_eq_mul_left h.hq.pos ht).le

theorem First.dyadic_floor (h : First 2 q (2^i)) :
    17≤ i ∧ 131072≤2^i := by
  have h₀ := h.dyadic_top.binary_floor
  have h₁ : 17≤ i := by
    by_contra! hh
    have h₂ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show i≤16 by omega)
    omega
  exact ⟨h₁,Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h₁⟩

theorem First.loss_times_gcd (h : First p q z) :
    mult p z ≤ (mult p z-mult p (q*z))*factorG p q z := by
  have hg : 0<factorG p q z := Nat.gcd_pos_of_pos_left _
    (h.hp.pos.trans_le (mult_lower (by have := h.hz;omega) _))
  have h₀ := h.quotient_loss
  have h₁ := Nat.le_mul_of_pos_left (mult p z) hg
  rw [Nat.sub_mul,one_mul] at h₀
  rw [mul_comm,Nat.mul_sub]
  omega

theorem CrossLast.end_loss (hc : CrossLast p q z 1 (q*z)) :
    (mult p z-mult p (q*z))*(a (q*z)/M (q*z)) < mult p z ∧
      mult p z ≤ (mult p z-mult p (q*z))*factorG p q z ∧
      a (q*z)/M (q*z)<factorG p q z := by
  have h₀ := hc.weighted_cost
  have h₁ := hc.source.loss_times_gcd
  have h₂ : (mult p z-mult p (q*z))*(a (q*z)/M (q*z))< mult p z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M (q*z))
    rw [mul_assoc,Nat.div_mul_cancel (modulus_dvd hc.size)]
    exact h₀
  exact ⟨h₂,h₁,Nat.lt_of_mul_lt_mul_left (h₂.trans_le h₁)⟩

theorem CrossLast.end_gain (hc : CrossLast 2 q (2^(i+1)) 1 d)
    (hd : d=q*2^(i+1)) :
    mult 2 (2^(i+1))*factorG 2 q (2^i)≤ mult 2 (d/2)*factorG 2 q (2^i) ∧
    mult 2 (d/2)*factorG 2 q (2^i)=(a d/M d)*mult 2 (2^i) ∧
    (a d/M d)*mult 2 (2^i)<factorG 2 q (2^(i+1))*mult 2 (2^i) := by
  have h₀ := hc.source.hq.two_le
  have h₁ := Nat.mul_le_mul_right (2^(i+1)) h₀
  have h₂ := hc.size
  have he : d=2^(i+1)*q := hd.trans (mul_comm ..)
  have hm : 2*(d/2)=d := by rw [pow_succ',mul_assoc] at he;omega
  have h₃ := hc.bound (d/2) (by omega) (by omega)
  have h₄ := (hc.ratio hc.source.hq he).1
  have h₅ : a d/M d<factorG 2 q (2^(i+1)) := by subst d;exact hc.end_loss.2.2
  refine ⟨Nat.mul_le_mul_right _ h₃,?_,Nat.mul_lt_mul_of_pos_right h₅
    (Nat.zero_lt_two.trans_le (mult_lower (by positivity) _))⟩
  apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d/2))
  rw [mul_right_comm,←mult_eq,hm,mul_assoc _ (mult 2 (2^i)),←h₄,
    mul_left_comm (a d/M d),Nat.div_mul_cancel (modulus_dvd h₂),mul_comm]

end A211384Track20
#print axioms A211384Track20.First.dyadic_top
#print axioms A211384Track20.First.dyadic_floor
#print axioms A211384Track20.First.loss_times_gcd
#print axioms A211384Track20.CrossLast.end_loss
#print axioms A211384Track20.CrossLast.end_gain
