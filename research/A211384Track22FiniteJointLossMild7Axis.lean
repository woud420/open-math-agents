import A211384Track22FiniteJointLossMild7Low

/-!
# Separating a repeated second prime by using the lower reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMild7Q (p q x i : Nat) :=
  if i=q then Q p (x/i) else jointMildQ p q x i

theorem joint_mild7_index (hp : IsPrime p) (ht : IsPrime t) (hx : 0<x)
    (hy : p*x=t*y) (he : t≠p) :
    t∈(p*x).primeFactors.erase p ∧ t∣x ∧ y=p*(x/t) := by
  have hp' := hp.large
  have hh := Finset.mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp ht,⟨y,hy⟩,(Nat.mul_pos (by omega : 0<p) hx).ne'⟩⟩
  have hd := (joint_mild_x hp hh).2.1
  refine ⟨hh,hd,?_⟩
  apply Nat.mul_left_cancel (Nat.zero_lt_of_lt ht.large)
  rw [Nat.mul_left_comm t, Nat.mul_div_cancel' hd,hy]

theorem joint_mild7_axis (hp : IsPrime p) (_hq : IsPrime q) (hx : 0<x)
    (hm : a (p*x)=modulus (p*x)) :
    a (p*x)∣(∏ r∈(p*x).primeFactors.erase p,jointMild7Q p q x r)*a (q*x) := by
  have hp' := hp.large
  rw [hm]
  by_contra hu
  obtain ⟨t,y,ht,hy,hb⟩ := missing_modulus hu
  apply hb
  by_cases he : t=p
  · rw [he] at hy
    rw [←Nat.mul_left_cancel (by omega : 0<p) hy]
    exact Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_mul_left ..)) _
  obtain ⟨hh,hd,hv⟩ := joint_mild7_index hp ht hx hy he
  have h₁ := Finset.dvd_prod_of_mem (jointMild7Q p q x) hh
  rw [jointMild7Q] at h₁
  rw [hv]
  split at h₁
  · rw [←quot]
    exact Nat.mul_dvd_mul h₁ (divides (dvd_trans (Nat.div_dvd_of_dvd hd) (Nat.dvd_mul_left ..)))
  apply dvd_trans (divides (Nat.dvd_mul_left (p*(x/t)) q))
  rw [Nat.mul_left_comm q,←quot]
  exact Nat.mul_dvd_mul h₁ (divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd)))

end A211384Rounding
#print axioms A211384Rounding.joint_mild7_index
#print axioms A211384Rounding.joint_mild7_axis
