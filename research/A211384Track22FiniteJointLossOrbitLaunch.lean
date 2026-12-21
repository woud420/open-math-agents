import A211384Track22FiniteJointLossOrbitInflate

/-!
# A forbidden cycle from two powers near a ratio of five to four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_rise (hh : 3*s<2*r) (hq : 3*(r*s)≤q) : JointOrbitRise q r s := by
  unfold JointOrbitRise
  have h₁ := Nat.mul_le_mul_left q hh
  rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q 3,
    Nat.mul_left_comm q 2] at h₁
  omega

theorem joint_orbit_launch (hx : 1<x) (hy : 1<y)
    (hl : 31*x<25*y) (hu : 200*y<251*x)
    (ho : ¬2∣z) (hz : x^6*y^6∣z) (hq : 3*(y^6*y^6)≤q) :
    JointOrbitCycle q z := by
  let f := fun i=>x^(6-i)*y^i
  have hp (i) (hi : i≤6) : JointOrbitPoint z (f i) := by
    have hd : f i∣z := dvd_trans (Nat.mul_dvd_mul
      (pow_dvd_pow x (Nat.sub_le 6 _)) (pow_dvd_pow y hi)) hz
    refine ⟨hd,?_,fun he=>ho (dvd_trans he hd)⟩
    by_cases hw : i=0
    · subst i
      exact lt_of_lt_of_le hx (le_trans (Nat.le_self_pow (by decide : (6:Nat)≠0) x)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
    exact lt_of_lt_of_le hy (le_trans (Nat.le_self_pow hw y)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
  have h₁ : 3*x^2<2*y^2 := by
    have h₂ := Nat.pow_lt_pow_left hl (by decide : (2:Nat)≠0)
    rw [Nat.mul_pow,Nat.mul_pow] at h₂
    omega
  have h₂ : y^3≤2*x^3 := by
    have h₃ := Nat.pow_lt_pow_left hu (by decide : (3:Nat)≠0)
    rw [Nat.mul_pow,Nat.mul_pow] at h₃
    omega
  have h₃ (i) (hi : i+2≤6) : JointOrbitRise q (f (i+2)) (f i) := by
    have hi₀ := Nat.pow_pos (n:=6-(i+2)) (by omega : 0<x)
    have hi₁ := Nat.pow_pos (n:=i) (by omega : 0<y)
    apply joint_orbit_rise
    · unfold f
      rw [show 6-i=6-(i+2)+2 by omega,Nat.pow_add,Nat.pow_add y i 2]
      exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq
        (Nat.mul_lt_mul_of_pos_right h₁ (Nat.mul_pos hi₀ hi₁)) (by ring))
    have h₄ : f (i+2)≤y^6 := by
      calc
        _ ≤ y^(6-(i+2))*y^(i+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by rw [←Nat.pow_add,Nat.sub_add_cancel hi]
    have h₅ : f i≤y^6 := by
      calc
        _ ≤ y^(6-i)*y^i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₄ h₅)) hq
  refine ⟨f 6, f 4, f 2, f 0, f 3, hp _ (by decide), hp _ (by decide),
    hp _ (by decide), hp _ (by decide), hp _ (by decide),
    h₃ 4 (by decide), h₃ 2 (by decide), .inl ⟨h₃ 0 (by decide),?_,?_⟩⟩
  · change x^3*y^3≤2*(x^6*y^0)
    exact le_trans (Nat.mul_le_mul_left _ h₂) (le_of_eq (by ring))
  change x^0*y^6≤2*(x^3*y^3)
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul_right (y^3) h₂) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_rise
#print axioms A211384Rounding.joint_orbit_launch
