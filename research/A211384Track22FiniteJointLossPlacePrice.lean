import A211384Track22FiniteJointLossPlaceFull

/-!
# The precise cost of errors in approximating the payment by two prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_place_price (hx : 0<x)
    (hb : b∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a (15*x)))
    (hy : a (15*x-1)<c*b) :
    a (2*x)*L 3 5 x<c*a (6*x) := by
  let u := a (10*x)
  let v := a (6*x)
  have hu : 0<u := positive (by omega)
  have hv : 0<v := positive (by omega)
  have he : L 3 5 x∣Nat.gcd (Nat.lcm u v) (a (15*x)) := by
    apply Nat.dvd_gcd
    · apply Nat.lcm_dvd
      · exact Nat.dvd_trans (divides (show 3*x∣6*x from ⟨2,by omega⟩)) (Nat.dvd_lcm_right ..)
      exact Nat.dvd_trans (divides (show 5*x∣10*x from ⟨2,by omega⟩)) (Nat.dvd_lcm_left ..)
    exact Nat.lcm_dvd (divides ⟨5,by omega⟩) (divides ⟨3,by omega⟩)
  have hh := Nat.mul_le_mul (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.lcm_pos hu hv)) hb)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.lcm_pos hu hv)) he)
  change b*L 3 5 x≤residual (Nat.lcm u v) (a (15*x))*Nat.gcd (Nat.lcm u v) (a (15*x)) at hh
  rw [residual_mul] at hh
  have h₁ : a (2*x)∣Nat.gcd u v :=
    Nat.dvd_gcd (divides ⟨5,by omega⟩) (divides ⟨3,by omega⟩)
  have h₂ := Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v hu) h₁) hh
  rw [Nat.gcd_mul_lcm] at h₂
  have h₃ : u≤a (15*x-1) := term_mono (by omega)
  have h₄ := lt_of_le_of_lt h₃ hy
  have hb' : 0<b := Nat.pos_of_dvd_of_pos hb
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.lcm_pos hu hv))
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  rw [Nat.mul_left_comm,←Nat.mul_assoc b,Nat.mul_comm b c]
  exact lt_of_le_of_lt h₂ (Nat.mul_lt_mul_of_pos_right h₄ hv)


theorem joint_place_forces {A B X Y T W Z D : Nat}
    (hz : Z=D*W) (hy : Y^2<Z)
    (hp : A*B<c*T) (hx : X*W<c*T) :
    (A*B)*(Y^2*X)<c^2*D*T^2 := by
  have h₁ := Nat.mul_lt_mul_of_lt_of_lt hp hx
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt h₁ hy
  rw [hz] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=W)
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h₂ (by ring))


theorem joint_place_both (hx : 0<x)
    (hb : b∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a (15*x)))
    (hy : a (15*x-1)<c*b) :
    a (5*x)*a (3*x)<c*a (6*x) ∧ a (2*x)*L 3 5 x<c*a (6*x) := by
  refine ⟨?_,joint_place_price hx hb hy⟩
  have hu := positive (by omega : 0<10*x)
  have hv := positive (by omega : 0<6*x)
  have he : b∣Q 2 (5*x)*Q 2 (3*x) := by
    rw [face_merge_lcm hu hv] at hb
    apply Nat.dvd_trans hb
    apply Nat.lcm_dvd
    · apply Nat.dvd_mul_right_of_dvd
      apply (residual_spec hu).mpr
      have hh := divides (show 5*x∣15*x from ⟨3,by omega⟩)
      rw [show 10*x=2*(5*x) by omega,←quot]
      exact Nat.mul_dvd_mul_left _ hh
    apply Nat.dvd_mul_left_of_dvd
    apply (residual_spec hv).mpr
    have hh := divides (show 3*x∣15*x from ⟨5,by omega⟩)
    rw [show 6*x=2*(3*x) by omega,←quot]
    exact Nat.mul_dvd_mul_left _ hh
  have hh := Nat.le_of_dvd (Nat.mul_pos (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega))) he
  have hr := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hh)
  have hv := lt_of_le_of_lt (term_mono (by omega : 2*(5*x)≤15*x-1)) hr
  have hw := Nat.mul_lt_mul_of_pos_right hv
    (Nat.mul_pos (positive (by omega : 0<5*x)) (positive (by omega : 0<3*x)))
  rw [Nat.mul_assoc c,Nat.mul_mul_mul_comm (Q 2 (5*x)),quot,quot,
    show 2*(3*x)=6*x by omega,Nat.mul_left_comm c] at hw
  exact Nat.lt_of_mul_lt_mul_left hw

end A211384Rounding
#print axioms A211384Rounding.joint_place_price
#print axioms A211384Rounding.joint_place_forces
#print axioms A211384Rounding.joint_place_both
