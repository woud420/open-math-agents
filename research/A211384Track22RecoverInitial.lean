import A211384Track22RecoverException

/-!
# The least quadratic failure must draw growth from other indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem least_ratio (hi : a w*a w < a (2*w))
    (hb : ∀ j, 1 < j → j < w → a (2*j) ≤ a j*a j) : HighRatio w := by
  have he : a w < Q 2 w :=
    Nat.lt_of_mul_lt_mul_right (by rwa [quot] : a w*a w < Q 2 w*a w)
  intro j hj ht
  rcases ht.eq_or_lt with hh|hh
  · rw [hh]
  have hx := hb j hj hh
  rw [←quot 2 j] at hx
  have hu := Nat.le_of_mul_le_mul_right hx (positive (by omega))
  rw [Nat.mul_comm (Q 2 w)]
  exact Nat.mul_le_mul hu he.le

theorem first_quadratic (h : Prior n) (hn : w < n)
    (hw : 1 < w) (hi : a w*a w < a (2*w)) :
    ∃ t, 1 < t ∧ t ≤ w ∧ a t*a t < a (2*t) ∧ HighRatio t ∧
      (2^17 ≤ t.log2 →
        ∃ p x r s, t < p*x ∧ p*x ≤ 2*t ∧ TieLeast p (p*x) ∧
          Factor x r ∧ Factor x s ∧ p < s ∧ s < r ∧ r < p*s ∧
          (p=2 → 3 ≤ (x.primeFactors.erase 2).card) ∧
          a (2*t) < 2*t*(a (p*x)-a (p*x-1))) := by
  let P (j : ℕ) := 1 < j ∧ a j*a j < a (2*j)
  have hh : ∃ j, P j := ⟨w,hw,hi⟩
  classical
  let t := Nat.find hh
  obtain ⟨ht,hg⟩ := (Nat.find_spec hh : P t)
  have hl : t ≤ w := Nat.find_min' hh ⟨hw,hi⟩
  have hu := least_ratio hg fun j hj hs =>
    Nat.le_of_not_lt (fun hx => Nat.find_min hh hs ⟨hj,hx⟩)
  exact ⟨t,ht,hl,hg,hu,fun hb => hu.exceptional h hb (hl.trans_lt hn) hg⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.least_ratio
#print axioms A211384Rounding.LastFall.first_quadratic
