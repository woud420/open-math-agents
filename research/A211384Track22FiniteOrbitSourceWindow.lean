import A211384Track22FiniteOrbitSourceExclusive
import A211384Track22OrbitSourceWindow

/-!
# Uniform growth along the upper part of every divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_source_window (h : Peak p q z)
    (hi : 0< i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hd : 0<d) (hl : 24*i*d≤q) (hx : 1<r) (he : z=d*(r*x)) :
    a z^i*a (q*x)≤a (z-1)^i*a (q*(r*x)) := by
  have hz := h.base
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  change 12*i≤w at hw
  change w+1=d*(r*x) at he
  obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := A211384Rounding.orbit_source_window hi hd hl hw
  have hu : q*x≤2*i*(k*w) := by
    rw [he,Nat.mul_left_comm q d,Nat.mul_left_comm 2 d] at h₂
    have h₄ := Nat.le_of_mul_le_mul_left h₂ hd
    rw [Nat.mul_left_comm q r] at h₄
    have h₅ := Nat.mul_le_mul_right (q*x) (show 2≤r by omega)
    omega
  have hv : (2*i+i)*(k*w)≤q*(r*x) := by
    rw [he,Nat.mul_left_comm q d] at h₃
    exact Nat.le_of_mul_le_mul_left h₃ hd
  have h₄ : (2*i+i)*(k*w)<p*q*(w+1) := by
    rw [Nat.mul_assoc p q]
    exact lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ hd) h₃) (lt_index hp' (by positivity))
  have h₅ := h.orbit_mixed_run (by omega : 0<2*i) (by nlinarith only [hp] : 16*((2*i+i)*(2*i+i))≤p)
    (by nlinarith only [hq]) (by omega) hk h₁ ho h₄
  exact le_trans (Nat.mul_le_mul_left _ (term_mono hu))
    (le_trans h₅ (Nat.mul_le_mul_left _ (term_mono hv)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_source_window
