import A211384Track20DropOnly

/-!
# An exact exponent ratio at a prime square predecessor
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
variable {j e : ℕ}

theorem ratio_period (hj : j%2=1) (he : 2∣e) (hh : k%e=j)
    (hv : (j/j.gcd e)*(r^(j.gcd e)+1)∣k/e) :
    j∣k ∧ 2*(r^(j.gcd e)+1)∣k/j-1 := by
  let g := j.gcd e
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega : 0<j)
  have hg₁ : g*(j/g)=j := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg₂ : g*(e/g)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hn : ¬2∣g := fun h => by have := h.trans (Nat.gcd_dvd_left j e);omega
  have h₂ : 2∣e/g := (Nat.prime_two.dvd_mul.mp (by rwa [hg₂] : 2∣g*(e/g))).resolve_left hn
  obtain ⟨b,hb⟩ := hv
  let R := r^g+1
  have h₁ : k=j*((e/g)*(R*b)+1) := by
    calc
      k = e*(k/e)+k%e := (Nat.div_add_mod k e).symm
      _ = e*((j/g)*R*b)+j := by rw [hb,hh]
      _ = g*(e/g)*((j/g)*R*b)+j := by rw [hg₂]
      _ = (g*(j/g))*((e/g)*(R*b))+j := by ring
      _ = _ := by rw [hg₁,mul_add j,mul_one]
  have h₃ : k/j=(e/g)*(R*b)+1 := by
    rw [h₁,Nat.mul_div_cancel_left _ (show 0<j by omega)]
  refine ⟨⟨_,h₁⟩,?_⟩
  rw [h₃,Nat.add_sub_cancel]
  exact Nat.mul_dvd_mul h₂ (dvd_mul_right ..)

theorem exact_exponent (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (ht : A211384Direct22.rise d=mult 2 (d-1)) :
    ∃ e j, 0<e ∧ 2∣e ∧ 2*e<k ∧ a p=r^e ∧ j=k%e ∧ j%2=1 ∧
      mult 2 (d-1)=r^j+1 ∧ j∣k ∧ 2*(r^(j.gcd e)+1)∣k/j-1 ∧
      (j/j.gcd e)*(r^(j.gcd e)+1)∣k/e := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  obtain ⟨e,j,he,he',hk,ha,hj,hj',hl,hw⟩ := exact_period hd hu hp hi hr hs ht
  have hh := ratio_period hj' he' hj.symm hw
  exact ⟨e,j,he,he',hk,ha,hj,hj',hl,hh.1,hh.2,hw⟩

end A211384Track20
#print axioms A211384Track20.ratio_period
#print axioms A211384Track20.exact_exponent
