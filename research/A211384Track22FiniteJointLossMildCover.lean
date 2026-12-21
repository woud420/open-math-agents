import A211384Track22FiniteJointLossMildClose

/-!
# A common divisor for the projected small-prime terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMildQ (p q x r : Nat) := Q p (q*(x/r))

theorem joint_mild_x (hp : IsPrime p) (hr : r∈(p*x).primeFactors.erase p) :
    Nat.Prime r ∧ r∣x ∧ 0<x/r := by
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hr
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp h
  have hd := (h₁.dvd_mul.mp h₂).resolve_left (fun h=>hne
    ((hp.factors _ h).resolve_left h₁.ne_one))
  exact ⟨h₁,hd,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h₃)) hd) h₁.pos⟩

theorem joint_mild_cover (hp : IsPrime p) (hq : IsPrime q) (hx : 0<x)
    (hm : a (p*x)=modulus (p*x)) (ha : a (q*(p*x))=modulus (q*(p*x))) :
    a (q*(p*x))≤(∏ r∈(p*x).primeFactors.erase p,jointMildQ p q x r)*a (q*x) := by
  have hp' := hp.large
  have hq' := hq.large
  have hz := Nat.le_mul_of_pos_right p hx
  have hu : ∀ t y, IsPrime t → p*x=t*y → a (q*y)∣
      (∏ r∈(p*x).primeFactors.erase p,jointMildQ p q x r)*a (q*x) := by
    intro t y ht hy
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
    rw [hv,Nat.mul_left_comm q,←quot p (q*(x/t))]
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (jointMildQ p q x) hh)
      (divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd)))
  have hv := end_cover_dvd hq (by omega : 1<p*x) hu
  rw [multiplier,multiplier,ha,hm,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul,←ha] at hv
  exact Nat.le_of_dvd (Nat.mul_pos (Finset.prod_pos fun _ hr=>
    q_pos (by omega) (Nat.mul_pos (by omega) (joint_mild_x hp hr).2.2))
    (positive (Nat.mul_pos (by omega) hx))) hv

end A211384Rounding
#print axioms A211384Rounding.joint_mild_x
#print axioms A211384Rounding.joint_mild_cover
