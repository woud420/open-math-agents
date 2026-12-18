import A211384Track20BlockCommon

/-!
# A power of two as exponent quotient bounds the common factor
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
variable {j e b : ℕ}

theorem small_common (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (hl : x∣mult 2 (d-1)) (hk : x∣mult 2 d)
    (hc : ((k%e).gcd k).Coprime (k/e)) :
    x∣k/e := by
  obtain ⟨he,he',_,ho,_,_,h₁,h₂⟩ := common_test hu hp hi hr hs ha hl hk
  let g := (k%e).gcd k
  have hg₁ : g∣k%e := Nat.gcd_dvd_left ..
  have hg₂ : g∣k := Nat.gcd_dvd_right ..
  have hg₃ : g%2=1 := by
    have : ¬2∣g := fun h => by have := h.trans hg₂;omega
    omega
  have hg₄ : g∣e := by
    apply hc.dvd_of_dvd_mul_right
    exact (Nat.dvd_add_left hg₁).mp (by rwa [Nat.div_add_mod])
  have hg₅ : 2*g∣e := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hg₃)).mul_dvd_of_dvd_of_dvd
    he' hg₄
  have h₃ : x∣r^e-1 := h₁.trans (lift_plus hr.pos hg₃ hg₅ (dvd_refl _)).2
  exact (Nat.dvd_gcd dvd_rfl h₃).trans h₂

theorem binary_blocks (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (ht : k/e=2^b) :
    (mult 2 (d-1)).gcd (mult 2 d)∣2^b := by
  rw [←ht]
  apply small_common hu hp hi hr hs ha (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have ho := (even_shape (by omega) (dvd_mul_right ..) hu.2.2.2.2 hr hs).2.1
  rw [ht]
  exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).of_dvd_left
    (Nat.gcd_dvd_right ..)).pow_right _

end A211384Track20
#print axioms A211384Track20.small_common
#print axioms A211384Track20.binary_blocks
