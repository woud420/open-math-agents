import A211384Track22RecoverGateRecord

/-!
# Unbounded multipliers along the powers of every prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem power_growth (hp : 2 ≤ p) (b d : ℕ) :
    ∃ k, d < k ∧ b*a (p^k) < a (p^(k+1)) := by
  obtain ⟨x,hx,hu⟩ := late_double (b*b) (p^(d+1))
  have hv := Nat.pow_pos (by omega : 0 < p) (n:=d+1)
  let k := Nat.log p x
  have hh : p^k ≤ x := Nat.pow_log_le_self _ (by omega)
  have hl : x < p^(k+1) := Nat.lt_pow_succ_log_self hp x
  have ht : d < k := by
    by_contra! he
    exact hl.not_ge ((Nat.pow_le_pow_right (by omega : 0 < p)
      (Nat.succ_le_succ he)).trans hx.le)
  have hy : 2*x ≤ p^(k+1+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul hp hl.le
  have hc := Nat.mul_lt_mul_of_pos_right hu (positive (by omega : 0 < x))
  rw [quot] at hc
  have hs := ((Nat.mul_le_mul_left (b*b) (term_mono hh)).trans_lt hc).trans_le (term_mono hy)
  by_cases he : b*a (p^k) < a (p^(k+1))
  · exact ⟨k,ht,he⟩
  refine ⟨k+1,by omega,?_⟩
  rw [Nat.mul_assoc] at hs
  exact (Nat.mul_le_mul_left b (le_of_not_gt he)).trans_lt hs

theorem power_multiplier (hp : IsPrime p) (b d : ℕ) :
    ∃ k, d < k ∧ b < multiplier (p^(k+1)) := by
  obtain ⟨k,hk,ht⟩ := power_growth hp.large b d
  refine ⟨k,hk,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=modulus (p^(k+1)))
  rw [multiplier_eq (Nat.pow_pos (by have := hp.large;omega)),Nat.pow_succ',
    power_modulus hp]
  rwa [Nat.pow_succ'] at ht

theorem multiple_power_multiplier (hp : IsPrime p) (b d s : ℕ) :
    ∃ r, d < r ∧ b < multiplier (p^r*p^s) := by
  obtain ⟨k,hk,hh⟩ := power_multiplier hp b (d+s)
  refine ⟨k+1-s,by omega,?_⟩
  rwa [←Nat.pow_add,Nat.sub_add_cancel (by omega : s ≤ k+1)]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_growth
#print axioms A211384Rounding.LastFall.power_multiplier
#print axioms A211384Rounding.LastFall.multiple_power_multiplier
