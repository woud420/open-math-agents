import A211384Track22FiniteJointLossPlaceDescent
import A211384Track22FiniteRatioCube

/-!
# Eliminating every polynomial error in the two-prime test uniformly in the second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_twin_rest_cube (hz : 15000≤z) :
    z≤(2*jointTwinRest (z/15))^3 ∧ jointTwinRest (z/15)<z := by
  let u := Nat.sqrt (5*(z/15))
  have hu : 10≤u := Nat.le_sqrt.mpr (by omega)
  have hv : u*u≤5*(z/15) := Nat.sqrt_le _
  have hh : u≤z/15/11 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    by_contra! h
    have h₀ : 90≤u := by omega
    nlinarith
  rw [jointTwinRest,min_eq_left hh]
  have h₁ : 5*(z/15)<(u+1)*(u+1) := Nat.lt_succ_sqrt _
  refine ⟨?_,by omega⟩
  have h₂ : z≤3*((u+1)*(u+1))+12 := by omega
  have h₃ := Nat.mul_le_mul_right (u*u) hu
  nlinarith

theorem joint_place_poly (b k w : Nat) :
    ∃ m, ∀ n z d, Prior n → m≤z → z≤n → d≤b*z^k →
      d^2*2^(10*w*jointLength z)≤9*a (jointTwinRest (z/15)) := by
  obtain ⟨m,hm⟩ := prior_power_uniform (b^2) (k*2+10*w)
  refine ⟨m+15000,?_⟩
  intro n z d h hz hn hd
  obtain ⟨hu,hv⟩ := joint_twin_rest_cube (by omega : 15000≤z)
  have hw := hm _ z _ h (by omega) hu (by omega)
  have hh := le_trans (Nat.pow_le_pow_right (by decide : 0<2) (joint_length_log (by omega : 0<z)))
    (Nat.log2_self_le (by omega))
  rw [Nat.pow_add,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow] at hw
  rw [Nat.mul_comm (10*w),Nat.pow_mul]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_left hh _))
    (le_trans hw (Nat.le_mul_of_pos_left _ (by decide)))

theorem joint_place_poly_descent (b k w : Nat) :
    ∃ m, ∀ q z d, Peak 2 q z → m≤z → ¬Nat.Prime z → ¬2∣z →
      (test 2 q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      0<d → d≤b*z^k → (residual (requirement 2 q z) d).primeFactors.card≤2 →
      (¬15∣z ∨ z.primeFactors.card≤9 ∨ ¬RungPanel (5*(z/15)) 5 213 7 ∨
        ¬JointTwinLines (z/15) w) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨m,hm⟩ := joint_place_poly b k w
  refine ⟨m+27,?_⟩
  intro q z d h hz hc ho hs hh hd hu ht hv
  have := h.pair.right.large
  exact h.joint_place_descent (by omega) hc hs hh ho ht hd
    (hm _ _ _ h.before (by omega) (Nat.le_mul_of_pos_left _ (by omega)) hu) hv

end A211384Rounding
#print axioms A211384Rounding.joint_twin_rest_cube
#print axioms A211384Rounding.joint_place_poly
#print axioms A211384Rounding.joint_place_poly_descent
