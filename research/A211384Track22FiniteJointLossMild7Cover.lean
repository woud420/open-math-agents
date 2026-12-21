import A211384Track22FiniteJointLossMild7Axis

/-!
# Removing the extra second prime from the projected product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild7_cover (hp : IsPrime p) (hq : IsPrime q) (hx : 0<x)
    (hm : a (p*x)=modulus (p*x)) (ha : a (q*(p*x))=modulus (q*(p*x))) :
    a (q*(p*x))≤(∏ r∈(p*x).primeFactors.erase p,jointMild7Q p q x r)*a (q*x) := by
  have hp' := hp.large
  have hq' := hq.large
  have hz := Nat.le_mul_of_pos_right p hx
  have hu : ∀ t y, IsPrime t → p*x=t*y → a (q*y)∣
      (∏ r∈(p*x).primeFactors.erase p,jointMild7Q p q x r)*a (q*x) := by
    intro t y ht hy
    by_cases he : t=p
    · rw [he] at hy
      rw [←Nat.mul_left_cancel (by omega : 0<p) hy]
      exact Nat.dvd_mul_left ..
    by_cases he' : t=q
    · subst t
      rw [←hy]
      exact joint_mild7_axis hp hq hx hm
    obtain ⟨hh,hd,hv⟩ := joint_mild7_index hp ht hx hy he
    have h₁ := Finset.dvd_prod_of_mem (jointMild7Q p q x) hh
    rw [jointMild7Q,if_neg he'] at h₁
    rw [hv,Nat.mul_left_comm q,←quot p (q*(x/t))]
    exact Nat.mul_dvd_mul h₁
      (divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd)))
  have hv := end_cover_dvd hq (by omega : 1<p*x) hu
  rw [multiplier,multiplier,ha,hm,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul,←ha] at hv
  apply Nat.le_of_dvd _ hv
  apply Nat.mul_pos _ (positive (Nat.mul_pos (by omega) hx))
  apply Finset.prod_pos
  intro i hi
  unfold jointMild7Q
  split
  · exact q_pos (by omega) (joint_mild_x hp hi).2.2
  exact q_pos (by omega) (Nat.mul_pos (by omega) (joint_mild_x hp hi).2.2)

end A211384Rounding
#print axioms A211384Rounding.joint_mild7_cover
