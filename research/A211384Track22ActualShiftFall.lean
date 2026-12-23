import A211384Track22ActualShiftClose

/-!
# The predecessor of a half index or an earlier fall on the same row
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem half_test (hs : 1 < s)
    (hd : Q 2 (2*s) < c)
    (hb : c ≤ Q 2 (s-1)) (hh : c*(a s-a (s-1)) ≤ a s) :
    Q 2 (2*s-1) < Q 2 s := by
  have he := cost (by decide : 0 < 2) (by omega : 3 ≤ 2*s)
    (Nat.le_refl _) (Nat.le_refl _)
  have hf := Nat.mul_le_mul_right (a (s-1)) hb
  rw [quot] at hf
  have hg := hf.trans (term_mono (by omega : 2*(s-1) ≤ 2*s-1))
  have ha := Nat.mul_le_mul_right (a s) hd
  change (Q 2 (2*s)+1)*a s ≤ _ at ha
  rw [Nat.add_mul,Nat.one_mul] at ha
  rw [Nat.mul_sub] at hh
  have hv : Q 2 (2*s)*a s ≤ a (2*s-1) := by omega
  have hk : Q 2 (2*s-1)*(Q 2 (2*s)*a s) < Q 2 (2*s)*a (2*s) := by
    have := positive (by decide : 0 < 2)
    exact (Nat.mul_le_mul_left _ hv).trans_lt (by omega)
  rw [Nat.mul_left_comm,←quot 2 s,←Nat.mul_assoc,←Nat.mul_assoc] at hk
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hk)

theorem half_alternative (hs : 1 < s)
    (hd : Q 2 (2*s) < c) :
    a s < c*(a s-a (s-1)) ∨ Q 2 (s-1) < c ∨
    ∃ j, s < j ∧ Exit 2 (2*s-1) (Q 2 (2*s-1)+1) j := by
  by_cases hh : a s < c*(a s-a (s-1))
  · exact .inl hh
  by_cases hb : Q 2 (s-1) < c
  · exact .inr (.inl hb)
  have ht := half_test hs hd (le_of_not_gt hb) (le_of_not_gt hh)
  exact .inr (.inr (exists_exit hs (by omega) ht (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_test
#print axioms A211384Rounding.LastFall.half_alternative
