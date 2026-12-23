import A211384Track22ActualNeighborTurnCost

/-!
# Two residues detect a unit step with no restrictions on the neighboring quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.odd_joint (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    a (3*z-2) = a (3*z-3)+1 ↔
      (Q 2 z+1 ∣ a (n-2)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) ∧
      (Q 2 z-1 ∣ a n-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) := by
  have hn := h.six_eq
  obtain ⟨he,_,hk,_⟩ := h.six_extra hp hz hu
  have hx := (h.six_even hp hz hu).1
  have hv := h.six_binary_bound hz
  have ht := (h.odd_lower hp hz hu hf).2.2
  have hh := (h.six_pre_chain hp hz hu hf).2.2
  have hu' : Q 2 z+1 ∣ a (n-2) := by
    rw [show n-2=2*(3*z-1) by omega,←quot,he]
    exact Nat.dvd_mul_right ..
  have hv' : Q 2 z-1 ∣ a n := by
    rw [show n=2*(3*z) by omega,←quot 2 (3*z),show Q 2 z-1=Q 2 (3*z) by omega]
    exact Nat.dvd_mul_right ..
  rw [show n-4=2*(3*z-2) by omega,show 3*z-3=3*z-2-1 by omega]
  apply joint_unit_iff (by omega) (by decide) (by omega) (by omega) hu' hv'
    (upper_coprime hx (by omega))
  rw [show 3*z-2-1=3*z-3 by omega,Nat.mul_comm (Q 2 z+1)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

theorem FirstTilt.odd_joint_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hc : ¬ (3*z-2).Prime)
    (hu' : Q 2 z+1 ∣ a (n-2)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1))
    (hv' : Q 2 z-1 ∣ a n-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) :
    Earlier n := by
  have hn := h.six_eq
  exact ⟨3*z-2,by omega,by omega,hc,by omega,by omega,by
    rw [←a_eq,←a_eq,show 3*z-2-1=3*z-3 by omega]
    exact (h.odd_joint hp hz hu hf).mpr ⟨hu',hv'⟩⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_joint
#print axioms A211384Rounding.LastFall.FirstTilt.odd_joint_descent
