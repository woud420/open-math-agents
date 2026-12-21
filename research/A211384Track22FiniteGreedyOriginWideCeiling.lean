import A211384Track22FiniteGreedyOriginWideHalfResult
import A211384Track22FiniteOrbitRoundLog

/-!
# A bound in terms of the prime divisors alone
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_log {d : Nat} (hd : 25≤d) : 32*(2*d+6)^2≤2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.pow_succ 2 d]
    nlinarith only [ih,Nat.mul_le_mul hd hd,Nat.zero_le d]

theorem Peak.origin_wide_size (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    p<z := by
  have hv := ((h.origin_eleven_repeated hz hs hf hh).resolve_left he).1.minimum
  have ha := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  by_contra! hl
  have hw : 25≤(z-1).log2 := (Nat.le_log2 (by omega : z-1≠0)).mpr (by omega)
  have hl' : 32*(2*(z-1).log2+6)^2≤p := le_trans (origin_wide_log hw)
    (le_trans ((Nat.le_log2 (by omega : z-1≠0)).mp (Nat.le_refl _)) (by omega))
  exact Nat.not_le_of_lt (h.orbit_round_log_square (by omega) hl' hl') ha.le

theorem origin_wide_ceiling (hp : p<z) (hi : i∈z.primeFactors) :
    p*(z/i)≤(p/i+1)*(z-1) := by
  have hi' := (Nat.mem_primeFactors.mp hi).1.pos
  have h₁ := (Nat.div_lt_iff_lt_mul hi').mp (show p/i<p/i+1 by omega)
  rw [Nat.mul_comm] at h₁
  apply Nat.le_of_mul_le_mul_left _ hi'
  rw [Nat.mul_left_comm,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi).2.1,
    ←Nat.mul_assoc i]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show p+1≤ i*(p/i+1) by omega))
  rw [Nat.succ_mul]
  conv_lhs => rw [show z=(z-1)+1 by omega,Nat.mul_succ]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_wide_log
#print axioms A211384Rounding.Peak.origin_wide_size
#print axioms A211384Rounding.origin_wide_ceiling
