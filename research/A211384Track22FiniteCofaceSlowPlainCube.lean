import A211384Track22FiniteCofaceSlowPlain

/-!
# A polynomial bound for all slots using the subcritical length estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_ceiling_cube (hz : 27≤z) :
    slowCeiling z^3≤64^3*(3*z)^8 := by
  have ht := tie_parent_universal (by omega : 0<3*(z-1))
  have hu := le_trans ht (Nat.pow_le_pow_left (by omega : 3*(z-1)≤3*z) _)
  rw [slowCeiling,Nat.mul_pow,←Nat.pow_mul,show 2*3=3*2 by decide,Nat.pow_mul,
    show 8=4*2 by decide,Nat.pow_mul (3*z)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)

theorem Peak.slow_plain_cube (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    p^3<8^3*(3*z)^4 ∨ q^3<64^3*(3*z)^8 := by
  rcases h.slow_both_sides hz hs hf with hp|hq
  · left
    have ht := tie_parent_universal (by omega : 0<3*(z-1))
    have hu := le_trans ht (Nat.pow_le_pow_left (by omega : 3*(z-1)≤3*z) _)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hp (by decide : 3≠0))
      (by rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ hu)
  exact .inr (lt_of_lt_of_le (Nat.pow_lt_pow_left hq (by decide : 3≠0)) (slow_ceiling_cube hz))

theorem Peak.slow_plain_cube_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hp : 8^3*(3*z)^4≤p^3) (hq : 64^3*(3*z)^8≤q^3) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.slow_plain_cube hz hs hf with hl|hl <;>omega

end A211384Rounding
#print axioms A211384Rounding.slow_ceiling_cube
#print axioms A211384Rounding.Peak.slow_plain_cube
#print axioms A211384Rounding.Peak.slow_plain_cube_descent
