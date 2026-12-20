import A211384Track22OriginEqualExact
import A211384Track22OriginRungProduct

/-!
# Keeping all four powers through the preceding quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem fourth_scale {J U R X Y C M : Nat} (hc : Y^4<3*M*C*X)
    (hh : X≤R*Y) (hj : J*R<M*U) (hy : Y≤3*J) :
    Y^3<3*M*C*R ∧ Y^4<9*M^2*C*U ∧ Y^8<27*M^3*C^2*(U*X) := by
  have ht := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hh)
  rw [Nat.pow_succ,←Nat.mul_assoc] at ht
  have hr := Nat.lt_of_mul_lt_mul_right ht
  have hu : Y^4<9*M^2*C*U := by
    have hv := Nat.mul_lt_mul_of_pos_left hj (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hr))
    rw [Nat.pow_succ']
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul hy (Nat.le_of_lt hr))
    rw [show 3*J*(3*M*C*R)=3*(3*M*C*(J*R)) by ac_rfl]
    apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hv (by decide : 0<3))
    rw [Nat.pow_two,show 9=3*3 by decide]
    ac_rfl
  refine ⟨hr,hu,?_⟩
  rw [show 8=4+4 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hu hc)
  rw [Nat.pow_succ M 2,Nat.pow_two C,show 27=9*3 by decide]
  ac_rfl

theorem Peak.fourth_slot (h : Peak p q z) (hz : 27≤z) (hp : 3≤p)
    (hh : a (z-1)<2*(slots p q z+1))
    (hc : a (z-1)^4<3*multiplier (p*q*z)*c*a z) :
    let M := multiplier (p*q*z)
    a (z-1)^3<3*M*c*Q p (q*z) ∧ a (z-1)^4<9*M^2*c*Q p z ∧
    a (z-1)^8<27*M^3*c^2*a (p*z) := by
  have hy := step_base_size (by omega : 26≤z)
  rw [←quot p z]
  exact fourth_scale hc (Nat.le_trans (h.interp_half (by omega) hp)
    (Nat.mul_le_mul_left _ (term_mono (by omega)))) (origin_slots_upper (h.crossing (by omega)))
    (by omega)

end A211384Rounding
#print axioms A211384Rounding.fourth_scale
#print axioms A211384Rounding.Peak.fourth_slot
