import A211384Track20PrimeOrder

/-!
# A prime exponent forces a large remainder after a prime square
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

theorem order_residue (hk : k.Prime) (hk₀ : 2<k)
    (hx : k∣x) (hm : x∣2^k-2^j) (hj : j%2=1) (hl : j≤k) :
    k∣2^((j-1)/2)-1 ∨ k∣2^((j-1)/2)+1 := by
  have h₀ : ¬k∣2 := fun h => hk₀.not_ge (Nat.le_of_dvd (by decide) h)
  have h₁ := (Nat.ModEq.pow_card_sub_one_eq_one hk
    (hk.coprime_iff_not_dvd.mpr h₀).symm).mul_right 2
  rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤k),one_mul] at h₁
  have h₂ := (Nat.modEq_iff_dvd'
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤k))).mpr (hx.trans hm)
  let u := 2^((j-1)/2)
  have h₃ : (2:ℕ)^j=2*u^2 := by
    unfold u
    rw [←pow_mul,←pow_succ']
    congr 1
    omega
  have h₄ : u^2 ≡ 1 [MOD k] := Nat.ModEq.cancel_left_of_coprime
    (hk.coprime_iff_not_dvd.mpr h₀).gcd_eq_one (by
      rw [←h₃,mul_one];exact h₂.trans h₁)
  have h₅ := (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos (by decide : 0<2)) : 1≤u^2)).mp h₄.symm
  rw [show u^2-1=(u+1)*(u-1) by simpa using Nat.pow_two_sub_pow_two u 1] at h₅
  exact (hk.dvd_mul.mp h₅).symm

theorem prime_square_order (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hs : a (2*d-1)=2^k) (hk : k.Prime)
    (hd : d.Prime) :
    k∣a (d-1) ∧ a d< mult 2 (d-1) ∧
    ∃ e j, a p=2^e ∧ j=k%e ∧ j%2=1 ∧ 7≤j ∧ j<e ∧ 126∣k-j ∧
      (k∣2^((j-1)/2)-1 ∨ k∣2^((j-1)/2)+1) ∧ k≤2^((j-1)/2)+1 := by
  have h₀ : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₁ := (prime_successor (by omega) (dvd_mul_right ..) hu.2.2.2.2 hs hk hd
    (dvd_mul_left ..) (by omega)).1
  have h₂ : a d< mult 2 (d-1) := by
    by_contra! h
    obtain ⟨h₃,h₄,_⟩ := A211384Direct22.prime_half (by omega) hu hd
      (half_control (by omega) Nat.prime_two hs) h
    exact (exact_two hu hp hi hs (h₃.trans h₄.symm)).1 hk
  obtain ⟨e,j,_,he,ha,hj,hj',h₇,h₈,h₉,ht,_⟩ := two_shape hu hp hi hs
  have h₃ : a (d-1)∣2^k-2^j := by
    have hh := increasing (show 2*(d-1)<2*d-1 by omega)
    rw [A211384Direct22.rise] at ht
    rw [←hs,show a (2*d-1)-2^j=a (2*(d-1)) by omega]
    exact term_dvd (dvd_mul_left ..)
  have h₄ := order_residue hk (by omega) h₁ h₃ hj' (by omega)
  have h₅ : 1<2^((j-1)/2) := one_lt_pow₀ (by decide : 1<2) (by omega)
  refine ⟨h₁,h₂,e,j,ha,hj,hj',h₇,h₈,h₉,h₄,?_⟩
  rcases h₄ with h|h <;> exact (Nat.le_of_dvd (by omega) h).trans (by omega)

end A211384Track20
#print axioms A211384Track20.order_residue
#print axioms A211384Track20.prime_square_order
