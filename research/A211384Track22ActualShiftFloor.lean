import A211384Track22ActualShiftJump

/-!
# A second jump from the crossing at the preceding quotient level
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem fast_cross (hs : 1 < s) (hs' : s ≤ x)
    (hd : Q 2 x < Q 2 s) (ht : (Q 2 x+1)*a z ≤ a s) :
    ∃ j, s < j ∧ j ≤ x ∧ Q 2 j < Q 2 (j-1) ∧
      a z < a j-a (j-1) ∧ a z < modulus j := by
  obtain ⟨j,hj,g⟩ := exists_exit hs hs' hd (Nat.lt_succ_self _)
  have hv := g.low j le_rfl g.upto
  have hw := g.high
  have he := crossing_step (by decide : 0 < 2) (by omega : 3 ≤ j) hw hv
  change a j+a 2 ≤ (Q 2 x+1)*(a j-a (j-1)) at he
  have hl := ht.trans (term_mono hj.le)
  have := positive (by decide : 0 < 2)
  have hf := Nat.lt_of_mul_lt_mul_left
    (show (Q 2 x+1)*a z < (Q 2 x+1)*(a j-a (j-1)) by omega)
  have := step_le (by omega : 3 ≤ j)
  exact ⟨j,hj,g.upto,by omega,hf,by omega⟩

theorem fast_half (hs : 1 < s) (hd : Q 2 (2*s) < c)
    (hc : c ≤ Q 2 (s-1)) (ha : c*a z ≤ a s)
    (ht : Q 2 s*a z ≤ a s) :
    a z < a s-a (s-1) ∨
    ∃ j, s < j ∧ j < 2*s ∧ Q 2 j < Q 2 (j-1) ∧
      a z < a j-a (j-1) ∧ a z < modulus j := by
  by_cases hl : a z < a s-a (s-1)
  · exact .inl hl
  have hh := half_test hs hd hc ((Nat.mul_le_mul_left _ (le_of_not_gt hl)).trans ha)
  obtain ⟨j,hj,hk,hg⟩ := fast_cross hs (by omega : s ≤ 2*s-1) hh
    ((Nat.mul_le_mul_right _ hh).trans ht)
  exact .inr ⟨j,hj,by omega,hg⟩

theorem half_rate (hz : 1 < z) (hs : 1 < s) (hd : Q 2 (2*s) < c)
    (hu : c ≤ Q 2 (2*s-1)) (hh : c ≤ Q 2 s)
    (hc : c ≤ Q 2 z) (hk : K 2 s ≤ a b)
    (ha : a (2*z)*a b ≤ a s) :
    Q 2 s*a z < a s := by
  have he := (binary_pitch_cost hs hu hd hh).2
  have hl := Nat.le_mul_of_pos_left (Q 2 s)
    (show 0 < c - Q 2 (2*s) by omega)
  have hv := (hl.trans_lt he).trans_le (Nat.mul_le_mul hc hk)
  have hg := Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm,quot] at hg
  exact hg.trans_le ha

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.fast_cross
#print axioms A211384Rounding.LastFall.fast_half
#print axioms A211384Rounding.LastFall.half_rate
