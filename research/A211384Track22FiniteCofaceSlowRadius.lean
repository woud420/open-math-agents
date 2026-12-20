import A211384Track22FiniteCofaceSlowExponent

/-!
# Uniform subpolynomial bound on the exceptional prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_radius_small (hz : 27≤z) (ht : 16≤z.log2.log2)
    (he : 8*k≤z.log2.log2) : slowRadius z^k<z := by
  have hl : 0<z.log2 := (Nat.le_log2 (show z≠0 by omega)).mpr (by omega : 2^1≤z)
  have hx := five_log_mono (by omega : 0<z-1) (Nat.sub_le (m:=1) z)
  have hy : 16≤z.log2 := le_trans (by decide : 16≤2^16) (le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) ht) ((Nat.le_log2 (by omega : z.log2≠0)).mp le_rfl))
  have hu : slowBound z≤2^(2*z.log2.log2+12) := by
    have hw : 4*(z-1).log2+16≤2^(z.log2.log2+4) := by
      rw [show z.log2.log2+4=z.log2.log2+1+3 by omega,Nat.pow_add]
      have := Nat.lt_log2_self (n:=z.log2)
      omega
    apply le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hw 2))
    rw [←Nat.pow_mul,show (16:Nat)=2^4 by decide,←Nat.pow_add,
      show 4+(z.log2.log2+4)*2=2*z.log2.log2+12 by omega]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu (Nat.sqrt z.log2+2)) k)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (slow_exponent hl ht he))
    ((Nat.le_log2 (by omega : z≠0)).mp le_rfl)

end A211384Rounding
#print axioms A211384Rounding.slow_radius_small
