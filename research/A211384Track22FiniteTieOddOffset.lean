import A211384Track22FiniteTieOddGroups

/-!
# Two tight cases for four odd prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_offset (h : Prior n) (hx : 1<x) (hk : 0<k)
    (hn : k*(3*(3*x))<n) (hl : 3*(3*(3*x))<n) :
    a (k*(3*x))*a (3*(3*x))*a (3*(3*x))≤a (k*(3*(3*x)))*a (3*(3*(3*x)))*a x := by
  have ha := h.product hk (by decide : 0<3) (by omega : 1<3*x) (.inr (by decide)) hn
  have hb := h.product (by decide : 0<3) (by decide : 0<3) (by omega : 1<3*x)
    (.inr (by decide)) hl
  have hc := h.product (by decide : 0<3) (by decide : 0<3) hx (.inr (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<3*(3*x)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<3*x))
    (positive (by omega : 0<3*x)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul ha hb) hc) (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tie_offset_small (h : Prior n) (hs : IsPrime s)
    (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤42*y) (hn : 42*y<n) (he : (p=7 ∧ r=11) ∨ (p=11 ∧ r=13)) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (21*y)*a (14*y)*a (s*(t*x)) := by
  have h₁ := lane_small_prime hs (by omega)
  have ht := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  have h₂ := Nat.mul_le_mul_right x (Nat.le_of_lt hk)
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₃ := Nat.mul_le_mul_right (t*x) (by omega : 77≤6*s)
    rw [Nat.mul_assoc] at h₃
    have ha := h.tie_offset (by omega : 1<s*(t*x)) (by decide : 0<2) (by omega) (by omega)
    have hb := Nat.mul_le_mul (term_mono (by omega : 7*(11*(t*x))≤2*(3*(s*(t*x)))))
      (term_mono (by omega : 7*(s*(t*x))≤3*(3*(s*(t*x)))))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hb
      (term_mono (by omega : 7*(11*(s*x))≤3*(3*(s*(t*x)))))) (Nat.le_trans ha
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (term_mono (by omega : 2*(3*(3*(s*(t*x))))≤14*y)) (term_mono
            (by omega : 3*(3*(3*(s*(t*x))))≤21*y)))) (Nat.le_of_eq (by ac_rfl)))))
  have h₃ := Nat.mul_le_mul_right (t*x) (by omega : 143≤9*s)
  rw [Nat.mul_assoc] at h₃
  have ha := h.tie_offset (by omega : 1<s*(t*x)) (by decide : 0<5) (by omega) (by omega)
  have hb := Nat.mul_le_mul (term_mono (by omega : 11*(s*(t*x))≤5*(3*(s*(t*x)))))
    (term_mono (by omega : 11*(13*(t*x))≤3*(3*(s*(t*x)))))
  exact Nat.le_trans (Nat.mul_le_mul hb
    (term_mono (by omega : 11*(13*(s*x))≤3*(3*(s*(t*x)))))) (Nat.le_trans ha
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_offset
#print axioms A211384Rounding.Prior.tie_offset_small
