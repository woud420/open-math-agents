import A211384Track22FiniteRatioPower

/-!
# Paying a polynomial cost from a cube root ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ratio_cube (b k : Nat) :
    ∃ w, ∀ n d v y, Prior n → 0<y → w≤d → d*y^3≤(2*v)^3 → v<n →
      b*d^k*a y≤a v := by
  obtain ⟨m,hm⟩ := prior_ratio_large (b*2^(3*k)) (3*k)
  refine ⟨(2*m)^3+1,?_⟩
  intro n d v y h hy hw hd hn
  have hh : m*y≤v := by
    apply Nat.le_of_not_lt
    intro hh
    have hi := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt hh)) 3
    rw [←Nat.mul_assoc,Nat.mul_pow (2*m)] at hi
    exact Nat.not_lt_of_ge (Nat.le_trans hd hi)
      (Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos hy))
  have hf := hm n v y h hy hh hn
  have ht := Nat.pow_le_pow_left hd k
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow] at ht
  have ha := Nat.mul_le_mul_right (a y) (Nat.mul_le_mul_left b ht)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hy (n:=3*k))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hf))

theorem prior_power_uniform (b k : Nat) :
    ∃ w, ∀ n d v, Prior n → w≤d → d≤(2*v)^3 → v<n → b*d^k≤a v := by
  obtain ⟨w,hw⟩ := ratio_cube b k
  refine ⟨w,?_⟩
  intro n d v h hd hv hn
  have := hw n d v 1 h (by decide) hd (by simpa using hv) hn
  rwa [show a 1=1 by decide,Nat.mul_one] at this

end A211384Rounding
#print axioms A211384Rounding.ratio_cube
#print axioms A211384Rounding.prior_power_uniform
