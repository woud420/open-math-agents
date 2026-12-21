import A211384Track22FiniteOrbitAccounts
import A211384Track22OriginSharpPeak

/-!
# A tripling that sees the entire binary jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_price (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) :
    ∃ d, 1<d ∧ d≤z ∧ Q 2 z*a (z-1)<Q 3 d ∧ packCeiling z≤Q 3 d := by
  let d := (2*z+2)/3
  have hd : 1<d := by dsimp [d];omega
  have hu : d≤z-1 := by dsimp [d];omega
  have hl : 2*z≤3*d := by dsimp [d];omega
  have hk := q_pos (by decide : 0<2) (by omega : 0<z)
  have hy := positive (by omega : 0<z-1)
  have h₁ := (h.binary_above_square hz hs hf hh).2
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  have h₂ := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ _) 2) h₁
  have h₃ : a (2*z)≤Q 3 d*a (z-1) := by
    exact le_trans (term_mono hl)
      (by rw [←quot 3 d];exact Nat.mul_le_mul_left _ (term_mono hu))
  refine ⟨d,hd,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ hk) (by rwa [quot])
  · unfold packCeiling
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*a (z-1))
    rw [Nat.mul_comm _ (2*a (z-1))]
    exact le_trans (Nat.mul_div_le _ _) (le_trans (Nat.sub_le _ _)
      (le_trans h₃ (Nat.mul_le_mul_left _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_price
