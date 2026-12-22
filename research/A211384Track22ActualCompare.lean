import A211384Track22ActualDegree

/-!
# A first maximum over every index in a finite range
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure Summit (n r : ℕ) : Prop where
  low : 257 ≤ r
  high : r ≤ n
  dominates : ∀ x, 257 ≤ x → x ≤ n → mass x ^ rank r ≤ mass r ^ rank x
  earlier : ∀ x, 257 ≤ x → x < r → mass x ^ rank r < mass r ^ rank x

theorem rank_pos (hx : 257 ≤ x) : 0 < rank x := lt_of_lt_of_le (by decide) (rank_start hx)

theorem mass_pos (hx : 0 < x) : 0 < mass x :=
  Nat.mul_pos (by decide : 0 < 2^35) (positive hx)

theorem mass_mono (hx : x ≤ y) : mass x ≤ mass y := Nat.mul_le_mul_left _ (term_mono hx)

theorem strict_combine (hu : 0 < u)
    (h : x^w ≤ y^u) (g : y^v < z^w) : x^v < z^u := by
  apply lt_of_not_ge
  intro h'
  exact g.not_ge (compare_trans hu h' h)

theorem summit_exists (hn : 257 ≤ n) : ∃ r, Summit n r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n < 257
    · exact ⟨n+1,hn,le_rfl,fun x hx hx' => by rw [show x = n+1 by omega],
        fun x hx hx' => by omega⟩
    obtain ⟨r,hr⟩ := ih (by omega)
    rcases lt_or_ge (mass r ^ rank (n+1)) (mass (n+1) ^ rank r) with h|h
    · have hh (x : ℕ) (hx : 257 ≤ x) (hx' : x < n+1) :
          mass x ^ rank (n+1) < mass (n+1) ^ rank x :=
        strict_combine (rank_pos hx) (hr.dominates x hx (by omega)) h
      refine ⟨n+1,hn,le_rfl,fun x hx hx' => ?_,hh⟩
      rcases Nat.eq_or_lt_of_le hx' with he|he
      · rw [he]
      exact (hh x hx he).le
    refine ⟨r,hr.low,hr.high.trans (Nat.le_succ _),fun x hx hx' => ?_,hr.earlier⟩
    rcases Nat.eq_or_lt_of_le hx' with he|he
    · rw [he]
      exact h
    exact hr.dominates _ hx (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strict_combine
#print axioms A211384Rounding.LastFall.summit_exists
