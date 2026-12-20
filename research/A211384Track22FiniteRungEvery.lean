import A211384Track22FiniteRungTriple

/-!
# Uniform descent tests covering every exponent at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_pattern_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (he : (∀ r∈z.primeFactors, r=p ∨ p^k<r) ∧
        3*multiplier (p*q*z)≤a (Nat.sqrt z) ∧ ¬RungPack z p k (3*k) ∨
      (∀ r∈rungFront p z k,p<r) ∧ 9*multiplier (p*q*z)^2≤a (Nat.sqrt z) ∧
        ScaleWidth p (rungFront p z k) 2 ∧ ¬RungPack z p k k) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases he with ⟨hl,hm,he⟩|⟨hl,hm,hw,he⟩
  · exact he (h.rung_triple_clear hz hs hf hh hp hk hl hm)
  exact he ((h.rung_clash hz hs hf hh hp hk hl hm).resolve_left (not_not.mpr hw))

theorem rung_every_power (b d : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 3≤p →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → multiplier (p*q*z)≤b*z^d →
      ∀ k, 0<k →
        ((∀ r∈z.primeFactors, r=p ∨ p^k<r) → RungPack z p k (3*k)) ∧
        ((∀ r∈rungFront p z k,p<r) → ScaleWidth p (rungFront p z k) 2 →
          RungPack z p k k) := by
  obtain ⟨w,hw⟩ := slot_root_power (b^2) (d*2)
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hs hf hh hm k hk
  have hq := h.pair.right.large
  have hu := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _ (Nat.mul_pos
    (by omega) (by omega)))
  rw [Nat.pow_mul,←Nat.mul_pow] at hu
  have hv := Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hm 2)) hu
  have hi : multiplier (p*q*z)≤multiplier (p*q*z)^2 := Nat.le_self_pow (by decide) _
  exact ⟨fun hl=>h.rung_triple_clear (by omega) hs hf hh hp hk hl (by omega),
    fun hl hw=>(h.rung_clash (by omega) hs hf hh hp hk hl (by omega)).resolve_left
      (not_not.mpr hw)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_pattern_descent
#print axioms A211384Rounding.rung_every_power
