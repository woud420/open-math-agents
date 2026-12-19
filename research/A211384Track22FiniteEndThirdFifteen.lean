import A211384Track22FiniteEndThirdBinary

/-!
# The overlapping pair 3 and 5
-/
namespace A211384Rounding

variable {t : Nat}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem end_binary_fifteen (ht : IsPrime t) (hl : 5<t)
    (hh : 2*a (3*(5*t)-1)<a (3*(5*t))) :
    Q 2 (5*t)*Q 2 (3*t)*Q 2 (3*5)*6 ≤ a (3*(5*t)-1) := by
  have hu : 14≤t := by
    apply Nat.le_of_not_lt
    intro hg
    have ho := odd_prime_not_even ht (by omega)
    have hn : t≠9 := by intro h9;subst t;have := ht.factors 3 ⟨3,rfl⟩;omega
    rcases (by omega : t=7 ∨ t=11 ∨ t=13) with rfl|rfl|rfl <;>
      exact Nat.not_lt_of_ge (by decide +kernel) hh
  have hc : ¬ThreeDistinct (3*(5*1)) := by
    rintro ⟨i,j,k,hi,hj,hk,hij,hik,hjk,h₁,h₂,h₃⟩
    rw [Nat.mul_one] at h₁ h₂ h₃
    have := prime_two_factors hi threePrime fivePrime h₁
    have := prime_two_factors hj threePrime fivePrime h₂
    have := prime_two_factors hk threePrime fivePrime h₃
    omega
  have hm : a (t*(3*(5*1)))=modulus (t*(3*(5*1))) := by
    rw [Nat.mul_one,Nat.mul_comm t,Nat.mul_assoc]
    exact reset_large (by omega) hh
  have hd := end_third_charge ht threePrime fivePrime (by decide) (by decide) hc hm
  rw [Nat.mul_one,Nat.mul_one,show multiplier (3*5)=2 by decide +kernel] at hd
  have ha : H 3 5 t≤2 := Nat.le_of_dvd (by decide) hd
  have he := delete_quot (by decide : 1<3) (by decide : 1<5) ht.large
  have hv : Q 3 (5*t)≤2*Q 3 t := by
    rw [←he,Nat.mul_comm 2]
    exact Nat.mul_le_mul (Nat.le_of_dvd (q_pos (by decide) (by omega))
      (residual_dvd ..)) ha
  have hw := Nat.mul_le_mul_right (a (5*t)) hv
  rw [quot, Nat.mul_assoc] at hw
  have hz := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (term_mono
    (by omega : 2*(5*t)≤3*(5*t)-1))) hh
  have hy := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hz hw)
  rw [←quot 2 (5*t)] at hy
  have hy' := Nat.mul_le_mul_right (a t) (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hy))
  rw [quot] at hy'
  have hd' : Q 2 (3*5)*6≤a t :=
    Nat.le_trans (by decide +kernel : Q 2 (3*5)*6≤a 14) (term_mono hu)
  have hj := Nat.mul_le_mul_left (Q 2 (3*t))
    (Nat.le_trans (Nat.mul_le_mul_left _ hd') hy')
  rw [quot] at hj
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
    Q 2 (5*t)*Q 2 (3*t)*Q 2 (3*5)*6=Q 2 (3*t)*(Q 2 (5*t)*(Q 2 (3*5)*6))))
      (Nat.le_trans hj (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.end_binary_fifteen
