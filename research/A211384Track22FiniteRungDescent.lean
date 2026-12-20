import A211384Track22FiniteRungSecond

/-!
# Descent tests from the three simultaneous resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hq : 3≤q)
    (he : (¬RungNeed p z 2) ∨
      (p=q ∧ ¬RungNeed p z 4) ∨
      (3≤p ∧ 27*multiplier (p*q*z)^3≤a (Nat.sqrt z)^4 ∧ ¬RungNeed p z 5) ∨
      (96*multiplier (p*q*z)^3≤a (Nat.sqrt z)^4 ∧ ¬RungTop (p*q) z 5) ∨
      (3≤p ∧ 81*multiplier (p*q*z)^5≤a (Nat.sqrt z)^6 ∧ ¬RungTop (p*q) z 7)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases he with he|⟨rfl,he⟩|⟨hp,hm,he⟩|⟨hm,he⟩|⟨hp,hm,he⟩
  · exact he (h.rung_base hz hs hf hh)
  · exact he (h.rung_equal hz hs hf hh)
  · exact he (h.rung_odd hz hs hf hh hp hm)
  · exact he (h.rung_six hz hs hf hh hq hm)
  exact he (h.rung_eight hz hs hf hh hp hq hm)

theorem rung_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 3≤q →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → multiplier (p*q*z)≤b*z^k →
      RungTop (p*q) z 5 ∧ (3≤p → RungNeed p z 5 ∧ RungTop (p*q) z 7) := by
  obtain ⟨w,hw⟩ := slot_root_power b k
  refine ⟨w+27,?_⟩
  intro p q z h hz hq hs hf hh hm
  have hp := h.pair.left.large
  have ha := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have ht := Nat.le_trans (Nat.mul_le_mul_left _ hm) ha
  have hy : 2≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have hx : 0<a (Nat.sqrt z) := positive (by omega)
  have hu (u c : Nat) (hc : c≤16^u) :
      c*multiplier (p*q*z)^u≤a (Nat.sqrt z)^(u+1) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
    rw [←Nat.mul_pow,Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_left ht _) (Nat.le_mul_of_pos_right _ hx)
  exact ⟨h.rung_six (by omega) hs hf hh hq (hu 3 96 (by decide)),
    fun hp'=>⟨h.rung_odd (by omega) hs hf hh hp' (hu 3 27 (by decide)),
      h.rung_eight (by omega) hs hf hh hp' hq (hu 5 81 (by decide))⟩⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_descent
#print axioms A211384Rounding.rung_polynomial
