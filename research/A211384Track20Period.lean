import A211384Track20BlockIff

/-!
# The exact period in terms of the exponent gcd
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

theorem period_iff (hr : 1<r) (hj : j%2=1) (he : 0<e) (ho : 2∣e) :
    r^j+1∣series (r^e) t ↔ (j/j.gcd e)*(r^(j.gcd e)+1)∣t := by
  let g := j.gcd e
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ he
  have hg₁ : g*(j/g)=j := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg₂ : g*(e/g)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hn : ¬2∣g := fun h => by have := h.trans (Nat.gcd_dvd_left j e);omega
  have h₂ : 2∣e/g := (Nat.prime_two.dvd_mul.mp (by rwa [hg₂] : 2∣g*(e/g))).resolve_left hn
  obtain ⟨E,hE⟩ := h₂
  have h₁ : 0<E := by by_contra! h;rw [hE,show E=0 by omega,mul_zero,mul_zero] at hg₂;omega
  have hj₁ : (j/g)%2=1 := by
    by_contra! hh
    have := Nat.mul_dvd_mul_left g (by omega : 2∣j/g)
    rw [hg₁] at this
    have := (dvd_mul_left 2 g).trans this
    omega
  have he₁ : (j/g).Coprime E := hc.of_dvd_right (by rw [hE];exact dvd_mul_left ..)
  have h := periodic_iff (t:=t) (one_lt_pow₀ hr hg.ne') hj₁ h₁ he₁
  rw [←pow_mul, hg₁,←pow_mul _ 2 E,←hE,←pow_mul,hg₂] at h
  exact h

theorem exact_period (hd : 26≤d) (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (ht : A211384Direct22.rise d=mult 2 (d-1)) :
    ∃ e j, 0<e ∧ 2∣e ∧ 2*e<k ∧ a p=r^e ∧ j=k%e ∧ j%2=1 ∧
      mult 2 (d-1)=r^j+1 ∧ (j/j.gcd e)*(r^(j.gcd e)+1)∣k/e := by
  have hp₀ : 3≤p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  rw [hi] at hs
  obtain ⟨_,hk,e,j,he,he',he₀,ha,hj,hj',_,hf⟩ :=
    before_square hp hp₀ hi hr hs hu.2.2.2.2
  rw [A211384Direct22.rise,←hu.2.2.2.2,hf,Nat.add_sub_cancel_left] at ht
  have h₀ := block_divisor hp hp₀ hi hr hs he he' ha hk
    (by rw [←hj,ht])
  rw [←ht] at h₀
  exact ⟨e,j,he,he',he₀,ha,hj,hj',ht.symm,(period_iff hr.one_lt hj' he he').mp h₀⟩

end A211384Track20
#print axioms A211384Track20.period_iff
#print axioms A211384Track20.exact_period
