import A211384Track22FiniteReturnBandStrict

/-!
# Saving a factor of two with a single final doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_band_gradient (h : Peak 2 q z) (hz : 26≤z)
    (hd : 1<d) (hl : d≤z) (hm : 2*(3^t+3)*z≤q) :
    Q 2 d*packCeiling z^t ≤ a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have ht := hm
  have hx := Nat.pow_pos (by decide : 0<3) (n:=t)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (Nat.mul_pos hx (by omega : 0<z-1))
  have hv : 2*((i+1)*d)≤q := by
    rw [Nat.mul_assoc,Nat.add_mul (3^t) 3] at ht
    rw [Nat.add_mul i,Nat.one_mul]
    rw [Nat.mul_sub,Nat.mul_one] at h₂
    omega
  have ht' := Nat.le_mul_of_pos_left ((i+1)*d) (Nat.two_pow_pos 1)
  rw [Nat.add_mul,Nat.one_mul] at ht' hv
  have hp := h.before.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<z-1)
    (by decide : 0<1) (by rw [Nat.one_mul];omega : 3^t*(1*(z-1))<2*q*z)
  rw [Nat.one_mul] at hp
  have hr := h.before.repeat_odd hd hi ho (by rw [Nat.add_mul,Nat.one_mul];omega : 2^1*((i+1)*d)≤q+d) (by omega : q<2*q*z)
  rw [Nat.pow_one] at hr
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ?_ (Nat.le_trans hp
    (term_mono h₁)))) hr
  exact Nat.le_trans (Nat.pow_le_pow_left (by have := (return_log_tri hz).1;omega) _)
    (Nat.le_mul_of_pos_right _ (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_band_gradient
