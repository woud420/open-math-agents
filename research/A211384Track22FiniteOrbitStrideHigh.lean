import A211384Track22FiniteOrbitStrideLog
import A211384Track22OrbitStrideFactor
import A211384Track22FiniteCofaceReflectWidth

/-!
# Every deletion below half the smaller side carries many powers of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q)
    (hd : r∣z) (hl : 2*r<p) :
    a (z-1)^i<cofaceFree p z (z/r) := by
  have hr := Nat.pos_of_dvd_of_pos hd (by omega : 0<z)
  have ht := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  obtain ⟨x,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hr]
  apply Nat.lt_of_mul_lt_mul_left (a:=a (r*x-1)^i)
  rw [←Nat.mul_pow,←sq]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left ht.le _) (h.orbit_stride_factor hr hi hp hw hq hl)

theorem Peak.orbit_stride_fail (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q)
    (hd : r∣z) (hl : 2*r<p) (hu : cofaceFree p z (z/r)≤a (z-1)^i) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge hu
    (h.orbit_stride_high hz hs hf hh hi hp hw hq hd hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_high
#print axioms A211384Rounding.Peak.orbit_stride_fail
