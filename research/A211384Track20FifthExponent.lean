import A211384Track20FifthDrop

/-!
# The exponent quotient exceeds 19/7 for gaps below B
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
variable {e : ℕ}

theorem fifth_exponent (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    Y<B → 2^19*(2^(e-j))^5<(2^j)^2 ∧ 5*e+21≤7*j ∧ 19*e+21≤7*k := by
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
  intro hy
  obtain ⟨D,C,hD,hC,_,h₅,h₆,h₇⟩ := side_residue hH hy hh hw hw₀ hl hb
  obtain ⟨h₈,h₉⟩ := scale_two hu hp hi hs ha
  have h₁₀ : ¬2∣B/A := Nat.prime_two.coprime_iff_not_dvd.mp
    (short_pair hu hp hi hs ha ht).2.2.1.symm
  obtain ⟨h₁₄,h₁₅⟩ := fifth_power hh hj rfl rfl hD hC (show A=B.gcd (2^j) from rfl)
    (Nat.dvd_gcd h₈ h₉) h₁₀ h₅ h₆ h₇
  change j+e*2=k at hk
  change j%2=1 at hi₂
  exact ⟨h₁₄,by omega,by omega⟩

end A211384Track20
#print axioms A211384Track20.fifth_exponent
