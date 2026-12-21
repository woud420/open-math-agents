import A211384Track22FiniteOrbitCodeEscape
import A211384Track22OrbitForkWindow

/-!
# Growth below every eligible divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fork_run (h : Peak p q z)
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (hl : 300*i*d≤q) (he : z=d*y)
    (hu : 5*u≤4*(q*y)) :
    a z^i*a u≤a (z-1)^i*a (q*y) := by
  have hz := h.base
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  change 24*i≤w at hw
  change w+1=d*y at he
  obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := A211384Rounding.orbit_fork_window hi hd hl hw
  have h₄ : (5*i+i)*(k*w)<p*q*(w+1) := by
    rw [Nat.mul_assoc p q]
    exact lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ hd) h₃) (lt_index hp' (by positivity))
  have h₅ := h.orbit_mixed_run (by omega : 0<5*i) (by nlinarith only [hp] : 16*((5*i+i)*(5*i+i))≤p)
    (by nlinarith only [hq,Nat.zero_le (i*i)]) (by omega) hk h₁ ho h₄
  rw [he,Nat.mul_left_comm q d,Nat.mul_left_comm 4 d,Nat.mul_left_comm 5 d] at h₂
  rw [he,Nat.mul_left_comm q d] at h₃
  have h₆ := Nat.le_of_mul_le_mul_left h₂ hd
  exact le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : u≤5*i*(k*w))))
    (le_trans h₅ (Nat.mul_le_mul_left _ (term_mono (Nat.le_of_mul_le_mul_left h₃ hd))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_run
