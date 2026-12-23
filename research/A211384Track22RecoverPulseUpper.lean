import A211384Track22RecoverPulseDepth

/-!
# A subexponential upper bound forced by bounded multipliers on one progression
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem power_upper (hi : 1 < i) (hb : ∀ p, 0 < p → multiplier (p*i) ≤ b) :
    ∃ c, ∀ t, a (i^(2*t)) ≤ 2^(c*i^t) := by
  let c := 4*b.factorial + a (i^(4*i))
  have hc : 4*b.factorial ≤ c := Nat.le_add_right _ _
  refine ⟨c,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hl : 2*t ≤ 4*i
    · have ht := term_mono (Nat.pow_le_pow_right (by omega : 0 < i) hl)
      have hu : a (i^(4*i)) ≤ c := Nat.le_add_left _ _
      exact ht.trans (hu.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos
        (by omega : 0 < i) (n:=t))).trans Nat.lt_two_pow_self.le))
    obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
    apply (cover_depth hi (by omega) hb).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih s (by omega)) i)).trans
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (depth_budget hi hc)

theorem bounded_after (hi : 1 < i) (hb : ∀ p, d < p → multiplier (p*i) ≤ b) :
    ∃ c, ∀ t, a (i^(2*t)) ≤ 2^(c*i^t) := by
  apply power_upper hi (b:=b+a (d*i))
  intro p hp
  by_cases hd : d < p
  · exact (hb p hd).trans (Nat.le_add_right ..)
  have hv := Nat.le_mul_of_pos_right (multiplier (p*i)) (modulus_pos (p*i))
  rw [multiplier_eq (Nat.mul_pos hp (by omega))] at hv
  exact (hv.trans (term_mono (Nat.mul_le_mul_right i (by omega)))).trans (Nat.le_add_left ..)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_upper
#print axioms A211384Rounding.LastFall.bounded_after
