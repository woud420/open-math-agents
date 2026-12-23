import A211384Track22RecoverSmoothFive

/-!
# No prime-power index just after the high half multiple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.smooth_power (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 4419 ≤ b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b))
    (hu : p.Prime) (k : ℕ) : 3*b+1 ≠ p*p^k := by
  have ht := h.floor
  have hh := (h.center_cover hp hq (by omega) he hc).1
  have hi := h.center_price hp hq hh
  have hv := (h.smooth_cost hp hq (by omega) he hc).2.1
  have ha := step_le (show 3 ≤ 3*b+1 by omega)
  rw [Nat.add_sub_cancel] at ha
  intro hf
  have hw : 7 ≤ p := by
    have hp₀ := hu.two_le
    have hd : p ∣ 3*b+1 := ⟨p^k,hf⟩
    have h₅ := h.smooth_five hp hq hb he hc
    by_contra! he'
    interval_cases p <;> omega
  have hg := Nat.mul_le_mul_right (p^k) hw
  have hy := joint_double (Nat.pow_pos hu.pos (n:=k))
  have hl := term_mono (by omega : 2*p^k ≤ b)
  have hm := power_modulus (prime_iff.mpr hu) k
  rw [←hf] at hm
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.smooth_power
