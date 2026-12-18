import A211384Track20ShortBlock

/-!
# Two equations for the preceding quotient at a prime square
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
variable {e j : ℕ}

theorem block_data (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (he : a p=r^e) (hj : j=k%e) :
    ∃ B h, 3≤B ∧ a (d-1)=(r^e-1)*B ∧
      mult 2 (d-1)*(a d-a (d-1))=r^j+1+h*a d ∧
      mult 2 (d-1)*B=r^j*series (r^e) (k/e) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 7≤p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p≤6 by omega) 2
    omega
  obtain ⟨m,hm⟩ := (shifted_half hp (by omega) hi).1
  have hm₀ : 3≤ m := by
    by_contra! hh
    have := Nat.mul_le_mul_left (p-1) (show m≤2 by omega)
    have : p^2≤4*p := by omega
    nlinarith
  have hb : a (d-1)=(r^e-1)*mult m (p-1) := by
    rw [←he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel,
      hm,mul_comm (p-1) m,mult_eq,mul_comm]
  have h₀ := nonincrease (by omega) hr hs hu
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le h₀
  obtain ⟨_,_,f,i,hf,_,_,ha,hi',_,_,hw⟩ :=
    before_square hp (by omega) hi hr (by rwa [←hi]) hu.2.2.2.2
  have hef : e=f := (pow_right_strictMono₀ hr.one_lt).injective (he.symm.trans ha)
  subst f
  rw [hi',←hj] at hw
  refine ⟨mult m (p-1),h,hm₀.trans (mult_lower (by omega) _),hb,?_,?_⟩
  · rw [mult_eq 2 d,mult_eq 2 (d-1)] at hw
    have h₁ := Nat.mul_sub_left_distrib (mult 2 (d-1)) (a d) (a (d-1))
    rw [h₁,hh,add_mul]
    rw [hh] at hw
    omega
  have h₁ : a (2*(d-1))+r^j=r^k := by rw [←hs]; have := hu.2.2.2.2;omega
  have h₂ := increasing (show 1<p by omega)
  rw [show a 1=1 by decide,he] at h₂
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h₂)
  rw [mul_assoc, mul_comm _ (r^e-1),←hb,←mult_eq,mul_assoc,
      show series (r^e) (k/e)*(r^e-1)=(r^e)^(k/e)-1 from
        geom_sum_mul_of_one_le h₂.le _,
      ←pow_mul,Nat.mul_sub (r^j),mul_one,←pow_add,hj,Nat.mod_add_div,←hj]
  omega

end A211384Track20
#print axioms A211384Track20.block_data
