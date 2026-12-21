import A211384Track22FiniteOrbitStrideBound
import A211384Track22OrbitStrideAbove

/-!
# Descent when both the smaller prime and the prime ratio exceed logarithmic thresholds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_upper (h : Peak p q z) (hz : 27≤z)
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q) :
    a z^(i+1)<a (z-1)^i*a (3*(z-1)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  exact h.orbit_stride_above hw hi hp hq

theorem Peak.orbit_stride_log (h : Peak p q z) (hz : 257≤z)
    (hp : 6*(2*(z-1).log2+6)≤p+2) (hq : 4*(p-1)*(2*(z-1).log2+6)≤q) :
    a z<a (z-1)^2 := by
  have hw := orbit_round_log_size (by omega : 256≤z-1)
  have ha := lt_of_lt_of_le (h.orbit_stride_upper (by omega) (by omega) hp (by omega) hq)
    (Nat.mul_le_mul_left _ (slow_triple (by omega) (by omega) (le_refl _)))
  rw [←Nat.pow_add,show 2*(z-1).log2+6+(2*(z-1).log2+8)=2*(2*(z-1).log2+6+1)
    by omega,Nat.pow_mul] at ha
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt ha (Nat.pow_le_pow_left hh _)

theorem Peak.orbit_stride_log_descent (h : Peak p q z) (hz : 257≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 6*(2*(z-1).log2+6)≤p+2) (hq : 4*(p-1)*(2*(z-1).log2+6)≤q) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have ha := h.orbit_stride_log hz hp hq
  have ht := h.modulus_square_high (by omega) hs hf hh
  have hu := (h.step_resets (by omega) (by omega) hs hf).1
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_upper
#print axioms A211384Rounding.Peak.orbit_stride_log
#print axioms A211384Rounding.Peak.orbit_stride_log_descent
