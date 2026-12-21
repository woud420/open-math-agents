import A211384Track22FiniteOrbitInterval
import A211384Track22FiniteGreedyOriginSize

/-!
# Controlling the whole window by one prime count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_window_width (hw : 26≤w) (hh : 40≤jointBits (w+1)) :
    OrbitCount w (30*(w.log2+2)/jointBits (w+1)) := by
  intro i hi he
  have h₀ : jointBits (w+1)≤jointBits i := by
    unfold jointBits jointLog
    rw [Nat.add_sub_cancel]
    have h₁ : 0<w.log2 := by
      apply (Nat.le_log2 (by omega : w≠0)).mpr
      omega
    exact Nat.succ_le_succ (five_log_mono h₁ (five_log_mono (by omega) (by omega)))
  have h₁ := joint_width (by omega : 1< i) (le_trans hh h₀)
  have h₂ := le_trans (span_length_count i) (span_length_bound (by omega : 1< i)).2
  have h₃ : jointLog i≤w.log2+2 := by
    have ht := Nat.lt_log2_self (n:=w)
    have hx := (Nat.le_log2 (by omega : i-1≠0)).mp (Nat.le_refl _)
    have hf : 2^(i-1).log2<2^(w.log2+3) := by
      rw [show w.log2+3=w.log2+1+2 by omega,Nat.pow_add]
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hf
    unfold jointLog
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<jointBits (w+1))).mpr
  rw [Nat.mul_comm]
  apply le_trans (Nat.mul_le_mul h₀ h₂)
  rw [Nat.mul_left_comm]
  omega

theorem Peak.orbit_width_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : 40≤jointBits z) (hl : p≤q) :
    p<16*(4*(30*(jointLog z+2)/jointBits z)+16)^2 := by
  have he := orbit_window_width (by omega : 26≤z-1) (by rwa [Nat.sub_add_cancel (by omega : 1≤z)])
  rw [Nat.sub_add_cancel (by omega : 1≤z)] at he
  exact h.orbit_interval_bound hz he hs hf hh hl

end A211384Rounding
#print axioms A211384Rounding.orbit_window_width
#print axioms A211384Rounding.Peak.orbit_width_bound
