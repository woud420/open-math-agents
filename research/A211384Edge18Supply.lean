import A211384Band18Scanned
import A211384Band18Count
import A211384Edge18Prime
import A211384Low18Binary

/-!
# Uniform fourth growth and descent at 32 times a prime
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Band18

theorem primes (hm : 2^127≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<4*m ∧ f i%16=11 :=
  supply scanned hm hk

theorem progression (m : ℕ) (hm : 2^128≤ m) : A211384Low18.Supply m :=
  primes (by norm_num at hm ⊢; omega) (by decide)

theorem fourth (hm : 200≤ m) : 20*a m<a (4*m) := by
  have ha := pos m (by omega)
  rcases le_total m (2^128) with ht|ht
  · have := forty_three hm ht
    omega
  by_contra! hb
  have h₀ := special_bound ht (by omega) hb
  obtain ⟨f,hf⟩ := primes (m:=m) (by norm_num at ht ⊢;omega) (k:=21) (by decide)
  let g : Fin 21 → ↥(special m (4*m)) := fun j =>
    ⟨f j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hf j).2.1,by have := (hf j).2.2.1;omega⟩,
      (hf j).1,(hf j).2.2.2,(hf j).2.2.1⟩⟩
  have h₁ := Fintype.card_le_of_injective g (fun _ _ e => f.injective (congrArg Subtype.val e))
  rw [Fintype.card_fin,Fintype.card_coe] at h₁
  have h₂ := Nat.mul_le_mul_right (a m) h₁
  omega

theorem prior_double (hm : 200≤ m) (hv : mult 2 (2*m)=2) : 11≤ mult 2 m := by
  have h := fourth hm
  rw [show 4*m=2*(2*m) by omega,mult_eq,hv,mult_eq] at h
  exact Nat.lt_of_mul_lt_mul_right (show 10*a m< mult 2 m*a m by omega)

theorem binary32_descent (hq : q.Prime) (hv : mult 2 (32*q)=2)
    (hw : 2< mult 2 (32*q-1)) : Earlier (64*q) := by
  by_contra he
  obtain ⟨_,ha,_⟩ := at32 hq hv hw he
  have := hq.two_le
  have hl := low_double (by omega) hv
  have h := fourth (show 200≤16*q by omega)
  rw [show 4*(16*q)=2*(32*q) by omega,mult_eq 2 (32*q),hv,ha] at h
  omega

theorem binary_descent (hl : FirstLow d) (hi : IsolatedBinary d) : Earlier (2*d) :=
  A211384Low18.isolated_descent progression hl hi

theorem first_joint (hl : FirstLow d) (he : ¬Earlier (2*d)) : Simultaneous 8 d :=
  A211384Low18.first_joint progression hl he

end A211384Edge18
#print axioms A211384Edge18.primes
#print axioms A211384Edge18.fourth
#print axioms A211384Edge18.prior_double
#print axioms A211384Edge18.binary32_descent
#print axioms A211384Edge18.binary_descent
#print axioms A211384Edge18.first_joint
