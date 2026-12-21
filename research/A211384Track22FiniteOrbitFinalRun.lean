import A211384Track22FiniteOrbitTrimPairDescent
import A211384Track22OrbitFinalWindow

/-!
# Amplifying the jump over the last fifth of the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_final_run (h : Peak p q z)
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hu : 5*u≤4*(q*z)) :
    a z^i*a u≤a (z-1)^i*a (q*z) := by
  have hz := h.base
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  change 24*i≤w at hw
  change 5*u≤4*(q*(w+1)) at hu
  obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := orbit_final_window hi hq hw
  have h₄ : (5*i+i)*(k*w)<p*q*(w+1) := by
    rw [Nat.mul_assoc p q]
    exact lt_of_le_of_lt h₃ (lt_index hp' (by positivity))
  have h₅ := h.orbit_mixed_run (by omega : 0<5*i) (by nlinarith only [hp] : 16*((5*i+i)*(5*i+i))≤p)
    (by nlinarith only [hq,Nat.zero_le (i*i)]) (by omega) hk h₁ ho h₄
  exact le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : u≤5*i*(k*w))))
    (le_trans h₅ (Nat.mul_le_mul_left _ (term_mono h₃)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_final_run
