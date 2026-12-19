import A211384Track22StepTest

/-!
# Uniform control of the extra term, including the even side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.step_origin (h : Peak p q z) (hz : 3≤z) :
    a (p*q)*(z-2)≤Q p z*a (q*z-1) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := term_mono (prev_index hq (by omega : 1<z))
  by_cases ho : p≠2
  · have hu := Nat.le_trans (growth.scale (by omega : 0<q) (z-1))
      (by rw [Nat.mul_comm _ q];exact hv)
    refine Nat.le_trans (Nat.mul_le_mul (h.ridge_origin (.inl ho)) (by omega : z-2≤z-1)) ?_
    rw [Nat.mul_right_comm,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  have he : p=2 := by omega
  subst p
  have ht : 2≤Q 2 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot]
    exact joint_double (by omega)
  let m := (z-1)/2
  have ha := growth.scale (by omega : 0<2*q) m
  have hb : m*(2*q)≤q*(z-1) := by
    rw [←Nat.mul_assoc,Nat.mul_comm _ q]
    exact Nat.mul_le_mul_left _ (by unfold m;omega)
  have hh := Nat.le_trans ha (Nat.le_trans (term_mono hb) hv)
  rw [Nat.mul_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (by unfold m;omega : z-2≤2*m)) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul ht hh

theorem Crossing.step_slots (h : Crossing p q z) (hj : 2≤slots p q z) :
    2*G p q z≤3*T p q z := by
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3≤slots p q z+1)) h.available
  omega

theorem Crossing.step_top (h : Crossing p q z) (hj : slots p q z≤1) :
    slots p q z=1 ∧ a (p*q*z)=modulus (p*q*z) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hn := Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (by omega : 0<z)
  have ht := mul_pos_of_step hn
  have := h.slots_ge
  have he := multiplier_eq hn
  rw [show multiplier (p*q*z)=1 by omega,Nat.one_mul] at he
  exact ⟨by omega,he.symm⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.step_origin
#print axioms A211384Rounding.Crossing.step_slots
#print axioms A211384Rounding.Crossing.step_top
