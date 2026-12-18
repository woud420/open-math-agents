import A211384Track20BlockExact

/-!
# An exact formula for the common part of the full earlier quotient and the final term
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

theorem full_factor (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) :
    let j := k%e
    let t := k/e
    let u := j.gcd (e*t)
    let g := u.gcd e
    (r^g+1)*((mult (p+1) (p-1)).gcd (a (2*d))) =
      (r^u+1)*((r^g+1).gcd (t/(u/g))) := by
  intro j t u g
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  obtain ⟨_,_,f,i,hf,ho,_,ha',hi',hj,_,hw⟩ :=
    before_square hp hp₀ hi hr (by rwa [←hi]) hu.2.2.2.2
  have hef : e=f := (pow_right_strictMono₀ hr.one_lt).injective (ha.symm.trans ha')
  subst f
  change i=j at hi'
  subst i
  obtain ⟨B,_,_,hz,_,hb⟩ := block_data hu hp hi hr hs ha (j:=j) rfl
  have hm : mult (p+1) (p-1)=mult 2 (d-1)*B := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<p-1))
    rw [←mult_eq,mul_assoc,show B*a (p-1)=a (d-1) by
      rw [hz,←ha,OMA.A211384.prime_increment p hp₀ hp,Nat.add_sub_cancel,mul_comm],
      ←mult_eq,show (p+1)*(p-1)=p^2-1 by simpa using (Nat.pow_two_sub_pow_two p 1).symm,
      show 2*(d-1)=p^2-1 by omega]
  have h₁ : a (2*d)=r^j+1+mult (p+1) (p-1)*(r^e-1) := by
    rw [hm,mul_assoc,mul_comm B,←hz,←mult_eq,add_comm]
    exact hw
  have hc : (r^j).Coprime (r^j+1) :=
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).symm
  rw [h₁,Nat.gcd_add_mul_left_right,hm,hb,hc.gcd_mul_left_cancel,Nat.gcd_comm]
  exact block_gcd hr.one_lt hj hf ho t

end A211384Track20
#print axioms A211384Track20.full_factor
