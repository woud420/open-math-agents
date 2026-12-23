import A211384Track22RecoverInnerFour

/-!
# Tracing a quadratic failure to a jump on four primes or an earlier failure
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem first_four (h : Prior n) (hn : w < n)
    (hw : 1 < w) (hi : a w*a w < a (2*w)) :
    ∃ u, 1 < u ∧ u ≤ w ∧ EarlierSquares u ∧ a u*a u < a (2*u) ∧
      (2^17 ≤ u.log2 →
        ∃ y p x, u ≤ 21*y ∧ y ≤ u ∧ y < p*x ∧ p*x ≤ 2*y ∧
          TieLeast p (p*x) ∧ 3 ≤ (x.primeFactors.erase p).card ∧
          a y^2 < 8*u^4*(a (p*x)-a (p*x-1)) ∧
          (y=u ∧ a (2*u) < 2*u*(a (p*x)-a (p*x-1)) ∨ 4*(p*x) ≤ 6*y+6)) := by
  let P (j : ℕ) := 1 < j ∧ a j*a j < a (2*j)
  have hh : ∃ j, P j := ⟨w,hw,hi⟩
  classical
  let u := Nat.find hh
  obtain ⟨hu,hg⟩ := (Nat.find_spec hh : P u)
  have hl : u ≤ w := Nat.find_min' hh ⟨hw,hi⟩
  have he : EarlierSquares u := by
    intro j hj ht
    rw [Nat.pow_two]
    exact Nat.le_of_not_lt (fun hx => Nat.find_min hh ht ⟨hj,hx⟩)
  exact ⟨u,hu,hl,he,hg,fun hb => he.four h (hl.trans_lt hn) hb hg⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.first_four
