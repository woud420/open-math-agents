import A211384Track22FiniteHalfRise

/-!
# Descent from either orientation at a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def HalfBranch (q z : Nat) :=
  (HalfObstruction (z-1) ∧ TallJump q z) ∨
  (TallJump 2 z ∧ 5*a (z-1)^3<51*a (q*(z-1)))

theorem Peak.half_branch (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) : HalfBranch q z := by
  have hu := (h.slot_minimum (by omega) hs hf hh).1
  have hy := step_base_size (by omega : 26≤z)
  have hm : 20≤slots 2 q z := by omega
  have hq := h.pair.right.large
  have ht := Nat.mul_le_mul_right z (by omega : 4≤2*q)
  have h₁ := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  have h₂ := Nat.le_trans (slot_gcd h.symm).1 (slot_gcd h.symm).2
  rw [slots_swap] at h₂
  have hi := h.area_short hz hs hf hh
  obtain ⟨_,hp',hq'⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases h.drop_at hz hs hf (by omega) (Nat.le_refl _) with hl|hr
  · have hc := h.before.half_obstruction (by omega) (by omega)
      (half_rise h.base hl hh hm h₁)
    have he := (hi.fall (h.crossing (by omega)) (by omega) (hl.high hh (by omega))).jump h
    rw [hq'] at he
    exact .inl ⟨hc,he⟩
  have he := (hi.symm.fall (h.symm.crossing (by omega)) (by omega)
    (hr.high hh (by omega))).jump h.symm
  rw [hp'] at he
  exact .inr ⟨he,half_rise h.base hr hh hm h₂⟩

theorem Peak.earlier_half (h : Peak 2 q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬HalfObstruction (z-1))
    (hl : 7*modulus (2*z)≤a (z-1)*a (2*z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.half_branch hz hs hf hh with ⟨he,_⟩|⟨he,_⟩
  · exact ho he
  exact Nat.not_lt_of_ge hl he

end A211384Rounding
#print axioms A211384Rounding.Peak.half_branch
#print axioms A211384Rounding.Peak.earlier_half
