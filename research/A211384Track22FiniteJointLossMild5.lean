import A211384Track22FiniteJointLossMildLift

/-!
# Deleting the least prime before or after multiplication by five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMildSource (p q x i : Nat) := a (5*p*(x/i))/a (q*(x/i))

theorem joint_mild_source (h : q∣5*p) :
    jointMildSource p q x i*a (q*(x/i))=a (5*p*(x/i)) :=
  Nat.div_mul_cancel (divides (Nat.mul_dvd_mul h (Nat.dvd_refl _)))

theorem joint_mild_axis (hp : IsPrime p) (hx : 0<x)
    (hm : a (p*x)=modulus (p*x)) :
    a (p*x)≤(∏ r∈(p*x).primeFactors.erase p,jointMildQ p 1 x r)*a x := by
  have hp' := hp.large
  have hz := Nat.le_mul_of_pos_right p hx
  simp only [Nat.one_mul,jointMildQ]
  apply Nat.le_of_dvd (Nat.mul_pos (Finset.prod_pos fun _ hr=>
    q_pos (by omega) (joint_mild_x hp hr).2.2) (positive hx))
  rw [hm]
  by_contra hu
  obtain ⟨t,y,ht,hy,hb⟩ := missing_modulus hu
  apply hb
  by_cases he : t=p
  · rw [he] at hy
    rw [←Nat.mul_left_cancel (by omega : 0<p) hy]
    exact Nat.dvd_mul_left ..
  have hh := Finset.mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp ht,⟨y,hy⟩,by omega⟩⟩
  have hd := (joint_mild_x hp hh).2.1
  have hv : y=p*(x/t) := by
    apply Nat.mul_left_cancel (Nat.zero_lt_of_lt ht.large)
    rw [Nat.mul_left_comm t, Nat.mul_div_cancel' hd,hy]
  rw [hv,←quot]
  exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun r=>Q p (x/r)) hh)
    (divides (Nat.div_dvd_of_dvd hd))

theorem joint_mild_sources (hp : IsPrime p) (hx : 0<x)
    (hm : a (p*x)=modulus (p*x)) (ha : a (5*(p*x))=modulus (5*(p*x)))
    (he : q=5 ∨ p=5 ∧ q=1) :
    a (5*(p*x))≤(∏ r∈(p*x).primeFactors.erase p,jointMildSource p q x r)*a (q*x) := by
  have hc := joint_mild_cover hp fivePrime hx hm ha
  rcases he with rfl|⟨rfl,rfl⟩
  · simpa only [jointMildSource,jointMildQ,Q,Nat.mul_assoc,Nat.mul_left_comm p 5] using hc
  have h₀ := joint_mild_axis hp hx hm
  apply le_trans hc
  apply le_trans (Nat.mul_le_mul_left _ h₀)
  rw [←Nat.mul_assoc,←Finset.prod_mul_distrib,Nat.one_mul]
  apply Nat.mul_le_mul_right
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i hi
  apply Nat.mul_right_cancel (positive (joint_mild_x hp hi).2.2)
  unfold jointMildQ jointMildSource
  rw [Nat.one_mul,Nat.mul_assoc,quot,quot,Nat.mul_assoc,
    Nat.div_mul_cancel (divides (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _))]

end A211384Rounding
#print axioms A211384Rounding.joint_mild_source
#print axioms A211384Rounding.joint_mild_axis
#print axioms A211384Rounding.joint_mild_sources
