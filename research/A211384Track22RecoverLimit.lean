import A211384Track22RecoverLong

/-!
# A joint violation of the two growth bounds requires a short interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- A simultaneous violation of the bounds from the actual overshoot test. -/
structure Miss (n p x w b : ℕ) : Prop where
  start : 2 ≤ x
  reach : (b+1)*a x ≤ a (p*(x+w))
  small : b*accumulated modulus x w < a x
  under : a (p*(x+w))-(b+1)*a x < (b+1)*accumulated (fee n) x w

theorem Miss.level (h : Miss n p x w b) : b+1 ≤ Q p (x+w) := by
  have ht := (Nat.mul_le_mul_left b (prefix_greedy h.start w))
  have he := h.reach
  have hm := h.small
  rw [Nat.mul_add] at ht
  rw [Nat.add_mul,Nat.one_mul,←quot] at he
  exact Nat.lt_of_mul_lt_mul_right (show b*a (x+w) < Q p (x+w)*a (x+w) by omega)

theorem Miss.shortfall (h : Miss n p x w b) : a (x+w) < a x + accumulated (fee n) x w := by
  have hh := Nat.mul_le_mul_right (a (x+w)) h.level
  rw [quot] at hh
  have ht := h.under
  apply Nat.lt_of_mul_lt_mul_left (a:=b+1)
  rw [Nat.mul_add]
  omega

theorem Miss.cutoff (h : Miss n p x w b) : 0 < w ∧ w ≤ 30 := by
  have ht := h.shortfall
  have hh := fees_at_most_two n x w
  refine ⟨?_,?_⟩
  · by_contra! he
    simp [show w=0 by omega,accumulated] at ht
  by_contra! he
  have := long_growth (by omega : 31 ≤ w) x
  omega

theorem Miss.earlier (h : Miss n p x w b) : Earlier n :=
  prefix_actual_descent h.start h.reach h.small h.under

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.level
#print axioms A211384Rounding.LastFall.Miss.shortfall
#print axioms A211384Rounding.LastFall.Miss.cutoff
#print axioms A211384Rounding.LastFall.Miss.earlier
