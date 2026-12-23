import A211384Track22RecoverOddLast

/-!
# A cubic inequality for the exceptional triple from earlier prime comparisons
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem low_product (h : Prior n) (ht : 0 < t) (hl : 105*t ≤ 2*w) (hn : w < n)
    (hi : 15*t ≤ 4*i) (hu : 12*i ≤ w) :
    (a (15*t)*a (21*t))^2*a (15*t)*a (14*t) ≤
      a (5*t)*a (7*t)*a (2*i)*a w^3 := by
  have h₁ : a (15*t)*a (15*t) ≤ a w*a (5*t) :=
    h.origin_short_product (by decide : 0 < 3) (by decide : 0 < 3)
      (by omega : 1 < 5*t) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  have h₂ : a (14*t)*a (21*t) ≤ a w*a (7*t) :=
    h.origin_short_product (by decide : 0 < 2) (by decide : 0 < 3)
      (by omega : 1 < 7*t) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  have h₃ : a (15*t)*a (21*t) ≤ a w*a (2*i) :=
    h.origin_short_product (by decide : 0 < 2) (by decide : 0 < 3)
      (by omega : 1 < 2*i) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  refine (le_of_eq ?_).trans (((Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)).trans
    (le_of_eq (by ring)))
  ring

theorem low_cube (h : Prior n) (ht : 0 < t) (hl : 105*t ≤ 2*w) (hn : w < n)
    (hi : 15*t ≤ 4*i) (hu : 12*i ≤ w)
    (hx : u*a (2*i) ≤ a (5*t)^2) (hy : v*a (14*t) ≤ a (7*t)^2)
    (hz : b*a (21*t) ≤ a (14*t)^2) :
    (u*v*b)*(a (15*t)*a (21*t))^3 ≤ (a (5*t)*a (7*t)*a w)^3 := by
  have he := low_product h ht hl hn hi hu
  apply Nat.le_of_mul_le_mul_right _
    (positive (by omega : 0 < 14*t))
  have hg := Nat.mul_le_mul (Nat.mul_le_mul_right (u*v) he) hz
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hx hy) (le_refl (a (5*t)*a (7*t)*a w^3*a (14*t)))
  refine (le_of_eq ?_).trans (hg.trans ((le_of_eq (by ring)).trans
    (hh.trans (le_of_eq (by ring)))))
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.low_product
#print axioms A211384Rounding.LastFall.low_cube
