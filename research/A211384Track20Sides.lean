import A211384Track20Last

/-!
# An earlier decrease at two distinct primes for exact squares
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
open A211384Reflect19.Aligned
variable {j : ℕ}

theorem outward (hp : p.Prime) (hp₀ : 8≤p) (hu : Bad (p^2))
    (hj : p-1=2*j) (he : ¬Cross j (j+1) 4) :
    mult 2 (p-1)*a (2*(p+1)) ≤ 6*(a p*scale p+1) ∧
    mult 2 (p-1)*mult 2 p ≤ 6*scale p := by
  have h₀ : j*((j+1)*4)=p^2-1 := by
    rw [show j*((j+1)*4)=(2*j+2)*(2*j) by ring,←hj,
      show p-1+2=p+1 by omega]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have h₁ := le_of_not_gt (mt (find_cross (by omega : 0<j)
    (by omega : 0<j+1) (by decide : 0<4)) he)
  have h₂ := Nat.mul_le_mul_right (a 4) (Nat.mul_le_mul_right (a ((j+1)*4)) h₁)
  rw [←mult_eq j ((j+1)*4),mul_right_comm,←mult_eq,h₀,
    show j*4=2*(p-1) by omega,show (j+1)*4=2*(p+1) by omega,
    mult_eq 2 (p-1),(scale_eq hp (by omega) hu).2,show a 4=6 by decide] at h₂
  have h₃ : mult 2 (p-1)*a (2*(p+1)) ≤ 6*(a p*scale p+1) := by
    apply Nat.le_of_mul_le_mul_left _ (pos _ (by omega : 0<p-1))
    exact le_trans (le_of_eq (by ring)) (h₂.trans_eq (by ring))
  refine ⟨h₃,?_⟩
  have h₄ := (Nat.mul_le_mul_left (mult 2 (p-1))
    (increasing (by omega : 2*p<2*(p+1))).le).trans h₃
  rw [mult_eq 2 p,←mul_assoc] at h₄
  have h₅ := increasing (show 4<p by omega)
  rw [show a 4=6 by decide] at h₅
  by_contra! hh
  have h₆ := Nat.mul_le_mul_right (a p) (show 6*scale p+1≤ mult 2 (p-1)*mult 2 p by omega)
  rw [add_mul,one_mul,mul_assoc,mul_comm (scale p)] at h₆
  rw [mul_add,mul_one] at h₄
  omega

theorem outward_exact (hp : p.Prime) (ha : a (p^2)=a p^2)
    (hj : p-1=2*j) :
    Cross j (j+1) 4 ∨
      (mult 2 (p-1)=2 ∧ mult 2 p=3 ∧ A211384Tri.OddCross (p-1)) := by
  have h₀ := prime_exact_large hp (by rw [←sq,←sq,ha])
  have h₁ := Nat.pow_le_pow_left h₀ 2
  have hu : Bad (p^2) := ⟨by omega,Nat.Prime.not_prime_pow (by decide),
    by omega,by omega,square_exact_unit hp (by omega) ha⟩
  have hp₀ : 8≤p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left (show p≤7 by omega) 2).trans (by decide)) hu
  by_cases he : Cross j (j+1) 4
  · exact Or.inl he
  have h₂ := (outward hp hp₀ hu hj he).2
  have h₄ : scale p=1 := by
    apply Nat.eq_of_mul_eq_mul_left (pos _ (by omega : 0<p-1))
    apply Nat.eq_of_mul_eq_mul_left (pos p hp.pos)
    have h := hu.2.2.2.2
    rw [ha,(scale_eq hp (by omega) hu).2,OMA.A211384.prime_increment p (by omega) hp] at h
    rw [OMA.A211384.prime_increment p (by omega) hp]
    nlinarith only [h]
  rw [h₄] at h₂
  obtain ⟨_,hz,_,_,hl,_⟩ := two_factors hp (by omega) hu ha
  have h₅ := Nat.mul_le_mul_right (mult 2 p) hz
  have h₆ := Nat.mul_le_mul_left (mult 2 (p-1)) (by omega : 3≤ mult 2 p)
  exact .inr ⟨by omega,by omega,A211384Tri.only_odd (by omega) (by omega)⟩

end A211384Track20
#print axioms A211384Track20.outward
#print axioms A211384Track20.outward_exact
