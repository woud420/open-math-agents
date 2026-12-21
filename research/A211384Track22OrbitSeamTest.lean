import A211384Track22OrbitSeamBalance

/-!
# A one-sided lower term test for a unit step at a divisor of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_unit {L U : Nat} (hx : x ≤ d) (hq : 3 ≤ q)
    (hs : L*a d=U*a q+1) (hb : b ∣ L*a x) (hc : b ∣ U*a (q-1))
    (hf : L*(a d-a x) ≤ 2*U)
    (hg : U*modulus q+1 < L*(a d-a x)+b) :
    a q=a (q-1)+1 := by
  have hi := gap (Nat.sub_le q 1)
  have hh := step_le hq
  have hm := Nat.mul_le_mul_left U (show a q-a (q-1)≤modulus q by omega)
  by_cases hv : 2 ≤ a q-a (q-1)
  · have hn := Nat.mul_le_mul_left U hv
    rw [Nat.mul_comm U 2] at hn
    have := (orbit_seam_balanced hx (Nat.sub_le q 1) hs hb hc (by omega) (by omega)).2
    omega
  omega

theorem orbit_seam_lower {L U : Nat} (hx : x ≤ d) (hq : 3 ≤ q)
    (hs : L*a d=U*a q+1) (hb : b ∣ L*a x) (hc : b ∣ U*a (q-1))
    (hf : L*(a d-a x) ≤ 2*U) (hu : a q ≠ a (q-1)+1) :
    L*(a d-a x)+b ≤ U*(a q-a (q-1))+1 ∧
    U*a (q-1)+b ≤ L*a x ∧ L*(a d-a x)+b ≤ U*modulus q+1 := by
  have hi := gap (Nat.sub_le q 1)
  have hh := step_le hq
  have hm := Nat.mul_le_mul_left U (show a q-a (q-1)≤modulus q by omega)
  have hn := Nat.mul_le_mul_left U (show 2 ≤ a q-a (q-1) by omega)
  rw [Nat.mul_comm U 2] at hn
  have := orbit_seam_balance hx (Nat.sub_le q 1) hs
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (by omega : U*a (q-1)<L*a x)) (Nat.dvd_sub hb hc)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_unit
#print axioms A211384Rounding.orbit_seam_lower
