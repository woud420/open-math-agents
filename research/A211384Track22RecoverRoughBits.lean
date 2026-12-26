import A211384Track22RecoverRoughScale

/-!
# Choosing the small factor cutoff at the scale of the composite
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L m : ℕ}

structure RoughWindow (z k L h : ℕ) : Prop extends StepWindow k L h where
  start : 33*k ≤ 32*Nat.log 2 z
  stop : 32*Nat.log 2 z < 33*(k+1)

theorem rough_window (hz : 2*2^512 ≤ Nat.log 2 z) (hk : k=32*Nat.log 2 z/33) :
    RoughWindow z k (Nat.log 2 k) (Nat.log 2 (Nat.log 2 k)+1) := by
  exact ⟨step_window (by omega),by omega,by omega⟩

theorem RoughWindow.bounds (hw : RoughWindow z k L h) :
    256*2^(L/2) ≤ k ∧ 256*(2^(14*h))^2 ≤ k ∧ 64*stepCut k L h ≤ 65*k ∧
    63*k ≤ 64*stepGain k L := by
  have hv := hw.toStepWindow.room
  have hl := hw.low
  have hh := hw.toStepWindow.depth
  have ha : 256*2^(L/2) ≤ k := by
    rw [show 256=2^8 by decide,←Nat.pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hw.left
  have hb : 256*(2^(14*h))^2 ≤ k := by
    rw [show 256=2^8 by decide,←Nat.pow_mul,←Nat.pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hw.left
  unfold stepCut stepGain
  omega

theorem RoughWindow.fits (hw : RoughWindow z k L h) :
    3*2^(stepCut k L h)*2^(14*h) ≤ z := by
  have hv := hw.bounds
  have hh := hw.toStepWindow.room
  have hl := hw.low
  have hu := hw.start
  have hp : z ≠ 0 := by
    intro he
    rw [he,show Nat.log 2 0 = 0 by decide] at hu
    omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by decide : 3 ≤ 2^2))).trans ?_
  rw [←Nat.pow_add,←Nat.pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_self 2 hp)

theorem rough_term (hd : 0 < d) : a d < 2^(d^2) := by
  have hh := (tie_mass_universal hd).trans
    (Nat.pow_le_pow_right hd (by decide : 3 ≤ 2*2))
  rw [Nat.pow_mul] at hh
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh))

theorem RoughWindow.term (hw : RoughWindow z k L h) :
    (18*z*a (2^(14*h)))^(13*h+1) ≤ 2^(stepGain k L*(14*h)) := by
  have hv := hw.bounds
  have hr := hw.toStepWindow.room
  have hl := hw.low
  have hh := hw.toStepWindow.depth
  have hu := hw.stop
  have ha := Nat.mul_le_mul (Nat.mul_le_mul (show 18 ≤ 2^5 by decide)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z).le)
    (rough_term (Nat.two_pow_pos (14*h))).le
  rw [←Nat.pow_add,←Nat.pow_add] at ha
  apply (Nat.pow_le_pow_left ha _).trans
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := Nat.mul_le_mul (show
    64*(5+(Nat.log 2 z).succ+(2^(14*h))^2) ≤ 67*k by omega)
    (show 10*(13*h+1) ≤ 131*h by omega)
  have h₂ := Nat.mul_le_mul_right h hv.2.2.2
  have h₃ := Nat.zero_le (k*h)
  linarith

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.rough_window
#print axioms A211384Rounding.LastFall.RoughWindow.bounds
#print axioms A211384Rounding.LastFall.RoughWindow.fits
#print axioms A211384Rounding.LastFall.rough_term
#print axioms A211384Rounding.LastFall.RoughWindow.term
