import A211384Track20Ratio
import A211384Aligned23Block

/-!
# The power of two case forces a large remainder and a factor of 126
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

theorem two_order (hm : 1323∣2^m-1) : 126∣m := by
  have hx : 1≤(2:ℕ)^m := Nat.pow_pos (by decide : 0<2)
  apply A211384Reflect19.Aligned.period (y:=1323) (r:=2) (by decide)
    ((Nat.modEq_iff_dvd' hx).mpr hm).symm
  · decide +kernel
  decide +kernel

theorem two_shape (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hs : a (2*d-1)=2^k) :
    ∃ e j, 2∣e ∧ 2*e<k ∧ a p=2^e ∧ j=k%e ∧ j%2=1 ∧
      7≤j ∧ j<e ∧ 126∣k-j ∧ A211384Direct22.rise d=2^j+1 ∧
      2^j∣a (d-1)*mult 2 (d-1) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  obtain ⟨h₁,h₂,h₃⟩ := jump64 hd hu hp hi hs
  have hs' := hs
  rw [hi] at hs'
  obtain ⟨_,hk,e,j,he,he',he₀,ha,hj,hj',hf,hw⟩ :=
    before_square hp hp₀ hi Nat.prime_two hs' hu.2.2.2.2
  have h₄ : A211384Direct22.rise d=2^j+1 := by
    rw [A211384Direct22.rise,←hu.2.2.2.2,hw,Nat.add_sub_cancel_left]
  have h₅ : 7≤j := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show j≤5 by omega)
    omega
  have h₆ : j<e := hj.trans_lt (Nat.mod_lt k he)
  have h₇ : a (2*(d-1))=2^j*(2^(k-j)-1) := by
    rw [show 2*(d-1)=p^2-1 by omega,Nat.mul_sub,mul_one,←pow_add,
      Nat.add_sub_of_le (by omega : j≤k),←hs',hf,Nat.add_sub_cancel]
  have h₈ : 1323∣a (2*(d-1)) := (show 1323∣a 120 by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel).trans (term_dvd h₁)
  rw [h₇] at h₈
  have hc : Nat.Coprime 1323 (2^j) := (show Nat.Coprime 1323 2 by decide).pow_right _
  refine ⟨e,j,he',he₀,ha,hj,hj',h₅,h₆,two_order (hc.dvd_of_dvd_mul_left h₈),h₄,?_⟩
  rw [mul_comm,←mult_eq,h₇]
  exact dvd_mul_right ..

end A211384Track20
#print axioms A211384Track20.two_order
#print axioms A211384Track20.two_shape
