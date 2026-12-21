import A211384Track22FiniteOrbitProject

/-!
# One repeated divisor forces a large doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000000
theorem Peak.orbit_lower (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : 2^1300≤s) (hq : s^8705≤q) (hd : s^8705∣z) :
    a (z-1)^27<Q 2 z^16 := by
  obtain ⟨x,he⟩ := hd
  have h₀ : 2^960≤s := by omega
  have h₁ : 2^34*s≤s^8705 := by
    have ht := Nat.pow_le_pow_right (by omega : 0<s) (by decide : 2≤8705)
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 2^34≤s)) (by rwa [←Nat.pow_two])
  have h₂ := le_trans h₁ hq
  have h₃ := le_trans h₁ (Nat.le_of_dvd (by omega : 0<z) (show s^8705∣z from ⟨x,he⟩))
  have hF := h.orbit_run ho (by omega) h₀ (t:=8704) he.symm
  have hL : OrbitRun (2*q*z) (Q 2 z) (q*x) s 512 := by
    refine ⟨h₀,?_,fun i hi hj=>hF.low i hi (by omega)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by decide : 512≤8704)))) hF.last
  have hT := h.orbit_run ho (by omega) h₀ (t:=8192) (x:=s^512*x)
    (by rw [←Nat.mul_assoc,←Nat.pow_add];exact he.symm)
  rw [Nat.mul_left_comm q] at hT
  obtain ⟨d,hd,hu,h₄,h₅⟩ := h.orbit_price hz hs hf hh
  have h₆ := h.orbit_join (by omega) (by omega) hs hf hl h₂ h₃ hL hT
    (by rw [Nat.mul_left_comm (s^512) q,Nat.mul_left_comm (s^8192) q,
          Nat.mul_left_comm s q,←Nat.mul_assoc (s^8192),←Nat.pow_add,
          ←Nat.mul_assoc s,←Nat.pow_succ']
        exact congrArg (q*·) he.symm)
    hd (le_trans hu (by rw [he];exact Nat.mul_le_mul_right _ hq))
  have hk := q_pos (by decide : 0<2) (by omega : 0<z)
  exact orbit_accounts_simple hk (orbit_accounts hk (positive (by omega)) h₄ h₅ h₆)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_lower
