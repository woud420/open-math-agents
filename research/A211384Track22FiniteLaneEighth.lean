import A211384Track22FiniteLaneCancel

/-!
# A cubic bound for the doubled term on the smallest support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.lane_eighth (h : Prior n) (hx : 1≤x) (hc : OddSupport 3 5 7 x)
    (hn : 210*x≤n) (hm : a (210*x)=modulus (210*x))
    (ht : a (2*(210*x))=modulus (2*(210*x))) :
    a (2*(210*x))*a (21*x)*a (15*x)≤a (210*x-1)^3 := by
  have hh := even_lane_upper hx hc hm ht
  have h₁ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<30*x) (.inr (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 60*x≤2*(30*x)))
    (term_mono (by omega : 84*x≤3*(30*x)))) (Nat.le_trans h₁ (Nat.mul_le_mul
      (term_mono (by omega : 2*(3*(30*x))≤210*x-1)) (term_mono (by omega : 30*x≤35*x))))
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (term_mono (by omega : 105*x≤210*x-1))
    (term_mono (by omega : 140*x≤210*x-1))) h₂
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<35*x))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ (Nat.le_of_eq (by ac_rfl)))))

theorem slot_gcd (h : Peak p q z) :
    slots p q z+1≤G p q z ∧ G p q z≤Q p z := by
  have hp := h.pair.left.large
  have hz := h.base
  have hv := q_pos (by omega : 0<p) (by omega : 0<z)
  have he := Nat.gcd_pos_of_pos_left (Q q z) hv
  have hl := Nat.div_le_self (G p q z-1) (C p q z)
  unfold slots at *
  unfold G at *
  exact ⟨by omega,Nat.le_of_dvd hv (Nat.gcd_dvd_left ..)⟩

theorem cube_break (hy : 0<y) (hu : y<2*u) (hx : y^2<4*x) :
    y^3<8*(u*x) := by
  rw [Nat.pow_succ]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx hy)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hu)) (by
      rw [show 8=4*2 by decide];exact Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_eighth
#print axioms A211384Rounding.slot_gcd
#print axioms A211384Rounding.cube_break
