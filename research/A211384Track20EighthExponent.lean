import A211384Track20EighthLarge

/-!
# A stronger exponent test and a uniform lower bound for the earlier modulus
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}
variable {e : ℕ}

theorem eighth_exponent (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    (Y<B → (2^(e-j))^8<(2^j)^3 ∧ 8*e<11*j ∧ 30*e<11*k) ∧
    (∀ r : ℕ, 0<r → Y≤r*B → (2^(e-j))^8<(4*r^3)^24*(2^j)^3) := by
  intro Y B j
  let A := B.gcd (2^j)
  obtain ⟨f,i,hf,_,ha',hi',hi₂,_,hi₀,h₀,_⟩ := two_shape hu hp hi hs
  have hef : e=f := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective
    (ha.symm.trans ha')
  subst f
  subst i
  have hj : j<e := hi₀
  have hk := Nat.mod_add_div k e
  rw [ht] at hk
  have hw : (2:ℕ)^e=2^j*2^(e-j) := by rw [←pow_add,Nat.add_sub_of_le hj.le]
  have hw₀ : 2≤(2:ℕ)^(e-j) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e-j by omega)
  have hd : 26≤d := by by_contra! h;exact bounded _ (by omega) hu
  have hp₀ := (scale_floor hu hp hi).1
  have hH : 1<(2:ℕ)^e := one_lt_pow₀ (by decide) (by omega)
  have hv := (coprime_drop hu hp hi hs ha (b:=1) ht).2
  obtain ⟨b,h,hB,hz,hl,hb⟩ := block_data hu hp hi Nat.prime_two hs ha (j:=j) rfl
  have hh : 0<h := by
    by_contra! h₁
    rw [show h=0 by omega,zero_mul,add_zero] at hl
    have h₂ := A211384Direct22.exact_rise (by omega) hu (half_control (by omega) Nat.prime_two hs)
      (by rw [hl];have h₃ := Nat.pow_lt_pow_right (by decide : 1<2) hj
          have h₄ : p<d := by nlinarith [Nat.sub_le (2*d) 1]
          have := increasing h₄
          omega)
    exact hv.ne h₂.1.symm
  have h₁ : B=b := by
    unfold B
    rw [hz,show a (p-1)=2^e-1 by rw [←ha,OMA.A211384.prime_increment p (by omega) hp,
      Nat.add_sub_cancel],Nat.mul_div_cancel_left _ (by omega)]
  have h₂ : a d=(2^e-1)*B+Y := by
    rw [h₁,←hz]
    have := increasing (show d-1<d by omega)
    unfold Y
    omega
  change mult 2 (d-1)*Y=2^j+1+h*a d at hl
  rw [ht,show series (2^e) 2=2^e+1 by simp [series,sum_range_succ,add_comm],←h₁] at hb
  rw [h₂] at hl
  obtain ⟨h₈,h₉⟩ := scale_two hu hp hi hs ha
  have h₁₀ : 64∣A := Nat.dvd_gcd h₈ h₉
  have h₁₁ : 0<A := Nat.gcd_pos_of_pos_right B (pow_pos (by decide : 0<2) j)
  have small : Y<B → (2^(e-j))^8<(2^j)^3 ∧ 8*e<11*j ∧ 30*e<11*k := by
    intro hy
    obtain ⟨D,C,hD,hC,_,h₅,h₆,h₇⟩ := side_residue hH hy hh hw hw₀ hl hb
    have h₁₂ := eighth_small hh hj rfl rfl hD hC (show A=B.gcd (2^j) from rfl)
      h₁₀ h₅ h₆ h₇
    refine ⟨h₁₂,?_⟩
    rw [←pow_mul,←pow_mul] at h₁₂
    have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₁₂
    change j+e*2=k at hk
    omega
  refine ⟨small,?_⟩
  intro r hr hy
  by_cases h : Y<B
  · exact (small h).1.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  obtain ⟨D,C,hD,_,h₅,h₆,h₇⟩ := upper_residue hH (by omega) hw hT hl hb
  exact eighth_large hh hj hr (by omega) rfl rfl hD (A:=A) rfl
    (by have := Nat.le_of_dvd h₁₁ h₁₀;omega) hT hy h₅ h₆ h₇

theorem eighth_modulus {l : ℕ} (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2)
    (hl : 11*k+48+72*l≤30*e) :
    let B := a (d-1)/a (p-1)
    2^l*B<a d-a (d-1) ∧ 2^l*B<M d ∧ 2^l*(p+1)<2*M d := by
  intro B
  have hd : 26≤d := by by_contra! h;exact bounded _ (by omega) hu
  have h₁ := (eighth_exponent hu hp hi hs ha ht).2
  have h₂ := Nat.mod_add_div k e
  rw [ht] at h₂
  have h₃ : 2^l*B<a d-a (d-1) := by
    by_contra! h
    have h₄ := h₁ (2^l) (by positivity) h
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_mul,←pow_mul,←pow_add] at h₄
    have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₄
    omega
  have h₄ := h₃.trans_le (greedy d (by omega))
  have h₅ := Nat.mul_le_mul_left (2^l) (scale_floor hu hp hi).2
  rw [mul_left_comm] at h₅
  exact ⟨h₃,h₄,h₅.trans_lt (Nat.mul_lt_mul_of_pos_left h₄ (by decide))⟩

end A211384Track20
#print axioms A211384Track20.eighth_exponent
#print axioms A211384Track20.eighth_modulus
