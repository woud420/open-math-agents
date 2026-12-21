import A211384Track22InterpPackReach

/-!
# Final block bound from the drop on the odd side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitCeiling (z : Nat) := (6*a (2*z))/(a (z-1)^2)

theorem Peak.orbit_inside (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q q z*a (z-1)<6*Q q (z-1))
    (hl : q*(z-1)≤i) (hu : i<q*z) : Q 2 i≤orbitCeiling z := by
  have h₀ := Nat.mul_le_mul_left (Q 2 i) (term_mono hl)
  rw [quot,←quot q (z-1)] at h₀
  have h₁ := term_mono (Nat.mul_le_mul_left 2 (Nat.le_of_lt hu))
  rw [←quot 2 (q*z),←quot q z] at h₁
  have h₂ := Nat.le_trans h₀ (Nat.le_trans h₁
    (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss)))
  have h₃ : Q 2 i*a (z-1)^2*Q q z ≤ 6*a (2*z)*Q q z := by
    rw [←quot 2 z,Nat.pow_two]
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl : Q 2 i*(a (z-1)*a (z-1))*Q q z =
        Q 2 i*(Q q z*a (z-1))*a (z-1))) ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hd))) ?_
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left 6 h₂) (Nat.le_of_eq (by ac_rfl)))
  have hp := h.pair.right.large
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (positive (by omega : 0<z-1)))).mpr
  exact Nat.le_of_mul_le_mul_right h₃ (q_pos (by omega) (by omega))

theorem Peak.orbit_fan (h : Peak 2 q z) (hz : 27≤z)
    (hd : Q q z*a (z-1)<6*Q q (z-1))
    (hi : 1<i) (ho : ¬2∣d) (hl : q*(z-1)≤d*i) (hu : d*i<q*z) :
    Q 2 i≤orbitCeiling z := by
  have hq := h.pair.right.large
  have he : 0<d := Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hl)
  exact Nat.le_trans (h.before.scale twoPrime hi he (.inr ho) (by rw [Nat.mul_assoc];omega))
    (h.orbit_inside hz hd hl hu)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_inside
#print axioms A211384Rounding.Peak.orbit_fan
