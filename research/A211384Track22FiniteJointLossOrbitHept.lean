import A211384Track22FiniteJointLossOrbitSpineDescent

/-!
# Three copies of the binary quotient, one copy of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointHept (z r : Nat) := Q 2 (z/r)^3*a (z/r)
def JointHept (z : Nat) := ∀ r∈z.primeFactors, 11≤r

theorem joint_hept_pos (hr : r∈z.primeFactors) : 0<z/r := by
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd) hp.pos

theorem joint_hept_binary (hz : 1<z) (ha : a (2*z)=modulus (2*z)) :
    Q 2 z≤∏ r∈z.primeFactors,Q 2 (z/r) := by
  let b := ∏ r∈z.primeFactors,Q 2 (z/r)
  have h₁ : K 2 z∣b := by
    by_contra hu
    obtain ⟨r,y,hr,_,he,hb⟩ := factor_missing twoPrime (by omega : 0<z) hu
    have hh : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨y,he⟩,by omega⟩
    have he' : z/r=y := by rw [he,Nat.mul_div_cancel_left _ (by have := hr.large; omega)]
    have hd := Finset.dvd_prod_of_mem (fun r=>Q 2 (z/r)) hh
    exact hb (dvd_trans (residual_dvd ..) (by rw [←he'];exact hd))
  have h₂ : 0<b := Finset.prod_pos fun r hr=>q_pos (by decide) (joint_hept_pos hr)
  have hf := Nat.le_of_dvd h₂ h₁
  rwa [←reset_quotient ha] at hf

theorem joint_hept_product (hz : 1<z)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) :
    Q 2 z^3*a z≤∏ r∈z.primeFactors,jointHept z r := by
  have h₁ : modulus z∣∏ r∈z.primeFactors,a (z/r) := by
    by_contra hu
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hu
    have hh : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    have he' : z/r=i := by rw [he,Nat.mul_div_cancel_left _ (by have := hr.large; omega)]
    exact hv (by rw [←he'];exact Finset.dvd_prod_of_mem (fun r=>a (z/r)) hh)
  have h₂ : 0<∏ r∈z.primeFactors,a (z/r) := Finset.prod_pos
    fun _ hr=>positive (joint_hept_pos hr)
  unfold jointHept
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (joint_hept_binary hz ha) _)
    (by rw [hm];exact Nat.le_of_dvd h₂ h₁)

end A211384Rounding
#print axioms A211384Rounding.joint_hept_pos
#print axioms A211384Rounding.joint_hept_binary
#print axioms A211384Rounding.joint_hept_product
