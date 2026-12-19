import A211384Track22StepPair

/-!
# An earlier witness when any of the three jumps is too small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def JumpThree (p q z : Nat) :=
  2*a (z-1)<a z ∧ 2*a (p*z-1)<a (p*z) ∧ 2*a (q*z-1)<a (q*z) ∧
  (ThreeDistinct z ∨ TwoSpans z)

theorem Peak.step_required (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) : JumpThree p q z := by
  obtain ⟨_,_,h₁,h₂⟩ := (h.crossing (by omega)).ridge_reset hb hs hf
  refine ⟨h.step_strict hz hb hs hf,h₁,h₂,?_⟩
  by_cases he : ThreeDistinct z
  · exact .inl he
  exact .inr (h.step_nopair hz hb hs hf he)

theorem Peak.step_test (h : Peak p q z) (hz : 24≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : ¬JumpThree p q z) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hc := h.crossing (by omega)
  exact hc.ridge_base hs fun he => hh (h.step_required hz (by omega) hs
    (hc.reset he.1 he.2 (by omega)))

theorem Peak.step_proposals (h : Peak p q z) (hz : 24≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) :
    (∃ i d, 1<i ∧ i≤z ∧ d∣a i ∧ ¬(test p q z).fits (proposal a i d z)) ↔
    ¬JumpThree p q z := by
  constructor
  · rintro ⟨i,d,_,_,_,hf⟩ ⟨_,h₁,h₂,_⟩
    have hc := h.crossing (by omega)
    have hp := lt_index hc.hp (by omega : 0<z)
    have hq := lt_index hc.hq (by omega : 0<z)
    exact hf (hc.reset (reset_large (by omega) h₁) (reset_large (by omega) h₂) proposal_pos)
  exact fun hh => ⟨z,1,by omega,Nat.le_refl _,Nat.one_dvd _,(h.step_test hz hs hh).1 1 (by decide)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.step_required
#print axioms A211384Rounding.Peak.step_test
#print axioms A211384Rounding.Peak.step_proposals
