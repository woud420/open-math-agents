import A211384Track22FiniteJointLossDescent

/-!
# A divisibility certificate attaining a prescribed upper exponent for one prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_value_dvd (hx : 0<x) (hy : 0<y) (hd : x∣y) (t : Nat) :
    x.factorization t≤y.factorization t :=
  ((Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr hd) t

theorem joint_value_mul (hx : 0<x) (hy : 0<y) (t : Nat) :
    (x*y).factorization t=x.factorization t+y.factorization t := by
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply]

theorem joint_value_pow (x n t : Nat) :
    (x^n).factorization t=n*x.factorization t := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem joint_value_cut (hx : 0<x) (ht : IsPrime t) (k : Nat) :
    ∃ b, 0<b ∧ b.factorization t≤k ∧
      ∀ y, 0<y → y∣x → y.factorization t≤k → y∣b := by
  obtain ⟨j,w,hj,hw⟩ := strip_power hx ht
  have hw' := Nat.pos_of_mul_pos_left (by omega : 0<t^j*w)
  have ht' := prime_iff.mp ht
  refine ⟨t^k*w,Nat.mul_pos (Nat.pow_pos ht'.pos) hw',?_,?_⟩
  · rw [joint_value_mul (Nat.pow_pos ht'.pos) hw',Nat.factorization_pow_self ht',
      Nat.factorization_eq_zero_of_not_dvd hw,Nat.add_zero]
  intro y hy hd hl
  apply (Nat.factorization_le_iff_dvd hy.ne' (Nat.mul_pos (Nat.pow_pos ht'.pos) hw').ne').mp
  intro s
  rw [joint_value_mul (Nat.pow_pos ht'.pos) hw']
  by_cases he : s=t
  · subst s
    rw [Nat.factorization_pow_self ht']
    omega
  have hv := joint_value_dvd hy hx hd s
  rw [hj,joint_value_mul (Nat.pow_pos ht'.pos) hw',ht'.factorization_pow,
    Finsupp.single_eq_of_ne he] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_value_dvd
#print axioms A211384Rounding.joint_value_mul
#print axioms A211384Rounding.joint_value_pow
#print axioms A211384Rounding.joint_value_cut
