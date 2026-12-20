import A211384Track22FiniteJointLossTwinSelect

/-!
# Any selected cover of the modulus must contain eight nearby primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_twin_forces {A B X Y T W Z D : Nat}
    (hz : Z=D*W) (hy : Y^2<Z)
    (hp : A*B<6*T) (hx : X*W<6*T) :
    (A*B)*(Y^2*X)<36*D*T^2 := by
  have h₁ := Nat.mul_lt_mul_of_lt_of_lt hp hx
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt h₁ hy
  rw [hz] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=W)
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h₂ (by ring))

theorem Prior.joint_twin_select (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (hp : a (5*x)*a (3*x)<6*a (6*x))
    (hr : a (2*x)*L 3 5 x<6*a (6*x))
    {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hd : 0<d) (hu : d≤a (jointTwinRest x))
    (hv : C 3 5 x∣d*(∏ r∈e,jointCharges x r)) :
    JointTwinPanel x e := by
  by_contra! ht
  have h₁ : a (15*x)=C 3 5 x*L 3 5 x := by
    rw [face_pair_mul (by decide) (by decide) (by omega),show 3*(5*x)=15*x by omega,hm]
  have h₂ := h.joint_twin_select_bound hn hx he ht
  have h₃ := Nat.le_of_dvd (Nat.mul_pos hd (Finset.prod_pos fun _ hr=>q_pos
    (by decide) (tie_mass_div (Finset.mem_filter.mp (he hr)).1).1)) hv
  apply Nat.not_lt_of_ge _ (joint_twin_forces h₁ hh hp hr)
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans h₃
    (Nat.mul_le_mul_right _ hu)))) h₂

end A211384Rounding
#print axioms A211384Rounding.joint_twin_forces
#print axioms A211384Rounding.Prior.joint_twin_select
