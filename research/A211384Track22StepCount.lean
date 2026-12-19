import A211384Track22StepHeight

/-!
# Comparing the number of available multiples to the larger side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_base_size (hz : 26≤z) : 2*(z-2)≤a (z-1) := by
  have hl := growth.scale (by decide : 0<18) ((z-1)/18)
  rw [show a 18=120 by decide,Nat.mul_comm _ 120] at hl
  exact Nat.le_trans (by omega : 2*(z-2)≤120*((z-1)/18))
    (Nat.le_trans hl (term_mono (by omega)))

theorem step_count {T G : Nat} (ha : (j+1)*(G-T)≤G) (hj : 0<j)
    (hh : T*(v+1)*m<G*(m+2)*v) :
    j*m<v*(m+2*(j+1)) := by
  have ht : j*G≤(j+1)*T := by
    rw [Nat.mul_sub,Nat.succ_mul j G] at ha
    omega
  have hu := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.mul_le_mul_right (v+1) ht))
    (by rw [Nat.mul_assoc (j+1),Nat.mul_assoc (j+1)];
        exact Nat.mul_lt_mul_of_pos_left hh (by omega))
  have hv : G*(j*((v+1)*m))<G*((j+1)*((m+2)*v)) := by
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le hu (Nat.le_of_eq (by ac_rfl)))
  have he := Nat.lt_of_mul_lt_mul_left hv
  rw [Nat.succ_mul v,Nat.mul_add j,Nat.add_mul m,Nat.mul_add (j+1),
    Nat.succ_mul j, Nat.mul_comm m v] at he
  rw [Nat.mul_add v,Nat.mul_comm _ (2*(j+1)),Nat.mul_comm 2 (j+1),Nat.mul_assoc (j+1)]
  omega

theorem step_half_count (hh : j*m<v*(m+2*(j+1))) :
    j<2*v ∨ m<4*v+2 := by
  by_cases hj : j<2*v
  · exact .inl hj
  right
  apply Nat.lt_of_not_ge
  intro hm
  have hl := Nat.mul_le_mul_right m (by omega : 2*v≤j)
  have hr := Nat.mul_le_mul_left j hm
  have he := Nat.mul_le_mul_right 2 (by omega : 2*v≤j)
  rw [Nat.mul_add,Nat.mul_left_comm j 4,Nat.mul_comm j v,Nat.mul_comm j 2] at hr
  rw [Nat.mul_assoc] at hl
  rw [Nat.mul_add v,Nat.mul_left_comm v 2,Nat.mul_add v,Nat.mul_one] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.step_base_size
#print axioms A211384Rounding.step_count
#print axioms A211384Rounding.step_half_count
