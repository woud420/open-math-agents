import A211384Track22FiniteOrbitSpanEqual
import A211384Track22OrbitStrideTop

/-!
# Linear thresholds for the smaller prime at widely separated sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_bound (h : Peak p q z) (hz : 27≤z)
    (hi : 2≤ i) (hp : 6*i≤p+2) (hp' : p≤2*(z-1))
    (hq : 4*(p-1)*i≤q) :
    a z^(i+1)<a (z-1)^i*a (3*(z-1)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  exact h.orbit_stride_top (by omega) hi hp hp' hq

theorem Peak.orbit_stride_limit (h : Peak p q z) (hz : 27≤z)
    (hp : 6*(2*k+6)≤p+2) (hp' : p≤2*(z-1))
    (hq : 4*(p-1)*(2*k+6)≤q) (he : OrbitCount (z-1) k) :
    a z<a (z-1)^2 := by
  have ha := lt_of_lt_of_le (h.orbit_stride_bound hz (by omega) hp hp' hq)
    (Nat.mul_le_mul_left _ (orbit_three_bound (by omega) he))
  rw [←Nat.pow_add,show 2*k+6+(2*k+8)=2*(2*k+6+1) by omega,Nat.pow_mul] at ha
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt ha (Nat.pow_le_pow_left hh _)

theorem Peak.orbit_stride_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 6*(2*k+6)≤p+2) (hp' : p≤2*(z-1))
    (hq : 4*(p-1)*(2*k+6)≤q) (he : OrbitCount (z-1) k) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have ha := h.orbit_stride_limit hz hp hp' hq he
  have ht := h.modulus_square_high hz hs hf hh
  have hu := (h.step_resets (by omega) (by omega) hs hf).1
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_bound
#print axioms A211384Rounding.Peak.orbit_stride_limit
#print axioms A211384Rounding.Peak.orbit_stride_descent
