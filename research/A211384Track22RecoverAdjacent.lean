import A211384Track22RecoverExact

/-!
# A first crossing forces simultaneous drops at consecutive doubling scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

/-- The last term strictly below the target, as used by the crossing lemma. -/
def Below (p x w b : ℕ) := a (p*(x+w-1)) < (b+1)*a x

theorem Below.band (h : Below p x w b) (hi : x ≤ i) (ht : i < x+w) :
    Q p i ≤ b := by
  by_contra! he
  have hh := Nat.mul_le_mul (show b+1 ≤ Q p i by omega) (term_mono hi)
  rw [quot] at hh
  exact h.not_ge (hh.trans (term_mono (Nat.mul_le_mul_left p (by omega))))

theorem Miss.drop_inside (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hi : x < 2*d) (ht : 2*d < x+w) :
    Q 2 (2*d) ≤ b ∧ b < Q 2 d := by
  have hs := h.start
  have hh := h.every_divisor hi ht.le (by omega : 0 < d) (by omega)
    (Nat.dvd_mul_left d 2)
  refine ⟨hu.band hi.le ht,Nat.lt_of_mul_lt_mul_right (a:=a d) ?_⟩
  rw [quot]
  exact hh.trans_le (term_mono hi.le)

theorem Miss.prime_pair (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hx : 5 ≤ x) (hi : x.Prime) (hr : 2*r+1 = x) :
    Q 2 (2*r) ≤ Q 2 x ∧ Q 2 x ≤ Q 2 (2*(r+1)) ∧ Q 2 (2*(r+1)) ≤ b ∧
      b < Q 2 r ∧ b < Q 2 (r+1) := by
  have hw := h.prime_first hx hi
  obtain ⟨ht,hl,hm⟩ := h.prime_double (hu.band (le_refl x) (by omega)) hx hi hr
  obtain ⟨hg,hh⟩ := h.drop_inside hu (show x < 2*(r+1) by omega) (by omega)
  refine ⟨ht,narrow_order (by omega) hg ?_,hg,hm,hh⟩
  have hp := prefix_greedy h.start w
  have hs := term_mono (show 2*(r+1) ≤ x+w by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left b (by omega)) h.small

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Below.band
#print axioms A211384Rounding.LastFall.Miss.drop_inside
#print axioms A211384Rounding.LastFall.Miss.prime_pair
