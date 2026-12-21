import A211384Track22FiniteOrbitMixedHigh
import A211384Track22OrbitMixedWindow

/-!
# Uniform growth after every proper deletion including the half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_middle (h : Peak p q (w+1))
    (hi : 0< i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤w)
    (hu : 2*u≤q*(w+1)) (hv : 5*(q*(w+1))≤6*v) :
    a (w+1)^i*a u≤a w^i*a v := by
  obtain ⟨k,hk,ho,h₀,h₁,h₂⟩ := orbit_mixed_window hi hq hw
  have hx := Nat.le_mul_of_pos_left i hi
  have ha : u≤2*i*(k*w) := by omega
  have hb : (2*i+i)*(k*w)≤v := by rw [show 2*i+i=3*i by omega];omega
  have h₃ := Nat.le_mul_of_pos_right q (show 0<w+1 by omega)
  have h₄ : (2*i+i)*(k*w)<p*q*(w+1) := by
    rw [show 2*i+i=3*i by omega,Nat.mul_assoc p q]
    exact lt_of_lt_of_le (by omega : 3*i*(k*w)<q*(w+1)) (Nat.le_mul_of_pos_left _ (by omega))
  exact le_trans (Nat.mul_le_mul_left _ (term_mono ha)) (le_trans
    (h.orbit_mixed_run (by omega : 0<2*i) (by nlinarith only [hp]) (by nlinarith only [hq])
      (by omega) hk h₀ ho h₄) (Nat.mul_le_mul_left _ (term_mono hb)))

theorem Peak.orbit_mixed_half (h : Peak p q z)
    (hi : 0< i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : 2*x≤z) :
    a z^i*a (q*x)≤a (z-1)^i*a (q*z) := by
  have hz := h.base
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  exact h.orbit_mixed_middle hi hp hq hw
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_right _ (by decide : 5≤6))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_middle
#print axioms A211384Rounding.Peak.orbit_mixed_half
