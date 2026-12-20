import A211384Track22OriginSpanLimit
import A211384Track22OriginScalePeak
import A211384Track22InterpTop

/-!
# A sixth power estimate from both sides of the slot comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_product {J U R X Y W M : Nat}
    (ha : U*Y^2<R*X) (hb : J*R<M*U) (hc : X≤R*W) (hj : Y≤3*J)
    (hw : W≤Y) (hy : 0<Y) :
    J*Y^2<M*X ∧ Y^3<9*M^2*U ∧ Y^6<27*M^3*(U*X) := by
  have hx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
  have ht : J*Y^2<M*X := by
    apply Nat.lt_of_mul_lt_mul_right (a:=U)
    apply Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by ac_rfl : J*Y^2*U=J*(U*Y^2)))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt ha)))
    rw [←Nat.mul_assoc,Nat.mul_right_comm M]
    exact Nat.mul_lt_mul_of_pos_right hb hx
  have hh : Y^3<9*M^2*U := by
    have h₁ := Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left M
      (Nat.le_trans hc (Nat.mul_le_mul_left R hw)))
    rw [Nat.pow_two,←Nat.mul_assoc,←Nat.mul_assoc] at h₁
    have h₂ := Nat.lt_of_mul_lt_mul_right h₁
    have h₃ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ (by omega : 0<J))
      (by rw [Nat.mul_left_comm J M];exact Nat.mul_le_mul_left M (Nat.le_of_lt hb))
    rw [Nat.pow_succ Y 2]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left hj 2))
    rw [Nat.mul_pow,Nat.pow_two J,Nat.mul_assoc (3^2),Nat.mul_assoc J,
      show 3^2=9 by decide,Nat.mul_assoc 9,Nat.pow_two M,Nat.mul_assoc M]
    exact Nat.mul_lt_mul_of_pos_left h₃ (by decide)
  refine ⟨ht,hh,?_⟩
  have h₁ : Y^3<3*M*X := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    have h₂ := Nat.mul_le_mul_right (Y^2) hj
    rw [Nat.mul_assoc] at h₂
    exact Nat.lt_of_le_of_lt h₂ (Nat.mul_lt_mul_of_pos_left ht (by decide))
  rw [show 6=3+3 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hh h₁)
  rw [Nat.pow_succ M 2,show 27=9*3 by decide]
  ac_rfl

theorem Peak.rung_product (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) :
    let M := multiplier (p*q*z)
    slots p q z*a (z-1)^2<M*a z ∧
    a (z-1)^3<9*M^2*Q p z ∧ a (z-1)^6<27*M^3*a (p*z) := by
  have hy := step_base_size (by omega : 26≤z)
  rw [←quot p z]
  exact A211384Rounding.rung_product (h.price_square_high hz hs hf hh)
    (origin_slots_upper (h.crossing (by omega))) (h.interp_half (by omega) hp)
    (by omega) (term_mono (by omega)) (by omega)

end A211384Rounding
#print axioms A211384Rounding.rung_product
#print axioms A211384Rounding.Peak.rung_product
