import A211384Track20ListGain

/-!
# The least product witnessing a mixed or odd prime decrease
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
structure First (p q z : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  ho : p≠2 ∨ q≠2
  hz : 1<z
  hd : mult p (q*z)< mult p z
  prior : ¬Decrease (p*q*z)

theorem first_iff : Decrease N ↔ ∃ p q z, First p q z ∧ p*q*z<N := by
  classical
  refine ⟨fun he => ?_,?_⟩
  · let D (t : ℕ) := ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
      1<z ∧ p*q*z=t ∧ mult p (q*z)< mult p z
    obtain ⟨p,q,z,hp,hq,ho,hz,hl,hd⟩ := he
    have ex : ∃ t, D t := ⟨_,p,q,z,hp,hq,ho,hz,rfl,hd⟩
    have hm := Nat.find_min' ex (show D (p*q*z) from ⟨p,q,z,hp,hq,ho,hz,rfl,hd⟩)
    obtain ⟨i,j,k,hi,hj,hij,hk,heq,hf⟩ := Nat.find_spec ex
    refine ⟨i,j,k,⟨hi,hj,hij,hk,hf,?_⟩,heq.trans_le hm |>.trans_lt hl⟩
    rintro ⟨u,v,w,hu,hv,ho',hw,ht,h'⟩
    exact Nat.find_min ex (ht.trans_eq heq) ⟨u,v,w,hu,hv,ho',hw,rfl,h'⟩
  rintro ⟨p,q,z,h,hl⟩
  exact ⟨p,q,z,h.hp,h.hq,h.ho,h.hz,hl,h.hd⟩

theorem First.odd (h : First p q z) : ¬2∣p ∨ ¬2∣q := by
  have := h.hp.eq_two_or_odd
  have := h.hq.eq_two_or_odd
  have := h.ho
  omega

theorem First.cross (h : First p q z) :
    a (p*q*z) < mult p z * mult q z * a z := by
  have h₀ := Nat.mul_lt_mul_of_pos_right h.hd
    (pos (q*z) (Nat.mul_pos h.hq.pos (by have := h.hz;omega)))
  rw [mul_assoc p q, mult_eq p (q*z),mul_assoc (mult p z),←mult_eq q]
  exact h₀

theorem First.swap (h : First p q z) : First q p z := by
  refine ⟨h.hq,h.hp,h.ho.symm,h.hz,?_,by rw [mul_comm q p];exact h.prior⟩
  apply Nat.lt_of_mul_lt_mul_right (a := a (p*z))
  rw [←mult_eq,←mul_assoc,mul_comm q p,mult_eq p z,←mul_assoc,mul_comm (mult q z)]
  exact h.cross

end A211384Track20
#print axioms A211384Track20.first_iff
#print axioms A211384Track20.First.odd
#print axioms A211384Track20.First.cross
#print axioms A211384Track20.First.swap
