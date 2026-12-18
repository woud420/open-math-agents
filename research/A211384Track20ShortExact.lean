import A211384Track20ShortLargePower

/-!
# A strict drop forces simultaneous lower bounds on the gap and binary exponent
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
variable {e : ℕ}

theorem short_binary_separation (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    let A := B.gcd (2^j)
    B^2<2^j*Y ∧ 126∣e ∧
    (Y<B → 28*A^2*2^(e-j)<2^j ∧ e+18≤2*j ∧ 5*e+18≤2*k ∧
      1024*(2^(e-j))^2<2^j ∧ 2*e+15≤3*j ∧ 8*e+15≤3*k) ∧
    ∀ r : ℕ, 0<r → Y≤r*B → (2^(e-j))^2<2*r^10*2^j := by
  intro Y B j A
  obtain ⟨f,i,hf,_,ha',hi',hi₂,_,hi₀,h₀,_⟩ := two_shape hu hp hi hs
  have hef : e=f := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective
    (ha.symm.trans ha')
  subst f
  subst i
  have hj : j<e := hi₀
  have hk := Nat.mod_add_div k e
  rw [ht] at hk
  have he' : 126∣e := by unfold j at *;omega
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
  obtain ⟨F,hF,h₃,_⟩ := full_remainder hH (by omega) h₂ hl hb
  have h₄ := Nat.mul_le_mul_right B (Nat.mul_le_mul_right B (show 1≤h from hh))
  rw [one_mul,←sq] at h₄
  rw [h₂] at hl
  have small : Y<B → 28*A^2*2^(e-j)<2^j ∧ e+18≤2*j ∧ 5*e+18≤2*k ∧
      1024*(2^(e-j))^2<2^j ∧ 2*e+15≤3*j ∧ 8*e+15≤3*k := by
    intro hy
    obtain ⟨D,C,hD,hC,_,h₅,h₆,h₇⟩ := side_residue hH hy hh hw hw₀ hl hb
    obtain ⟨h₈,h₉⟩ := scale_two hu hp hi hs ha
    have h₁₀ : ¬2∣B/A := Nat.prime_two.coprime_iff_not_dvd.mp
      (short_pair hu hp hi hs ha ht).2.2.1.symm
    have h₁₁ := (side_quarter hD hC hh h₅ h₆ h₇).2
    obtain ⟨h₁₂,h₁₃⟩ := side_power hh hj rfl rfl hD (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      (Nat.dvd_gcd h₈ h₉) h₁₀ h₅ h₇ h₁₁
    change j+e*2=k at hk
    obtain ⟨h₁₄,h₁₅⟩ := stronger_power hh hj rfl rfl hD hC (show A=B.gcd (2^j) from rfl)
      (Nat.dvd_gcd h₈ h₉) h₁₀ h₅ h₆ h₇
    change j%2=1 at hi₂
    exact ⟨h₁₂,by omega,by omega,h₁₄,by omega,by omega⟩
  refine ⟨by omega,he',small,?_⟩
  intro r hr hy
  by_cases h : Y<B
  · have := (small h).2.2.2.1
    have hh' := Nat.le_mul_of_pos_left (2^j) (by positivity : 0<2*r^10)
    omega
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  obtain ⟨D,C,hD,_,h₅,h₆,h₇⟩ := upper_residue hH (by omega) hw hT hl hb
  exact upper_power hh hj hr (by omega) rfl rfl hD (A:=A) rfl hT hy h₅ h₆ h₇

end A211384Track20
#print axioms A211384Track20.short_binary_separation
