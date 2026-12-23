import A211384Track22RecoverScale

/-!
# Small divisors obstruct a simultaneous failure of the two recovery bounds
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Miss.grid_exclusion (h : Miss n p x w b) (ha : Prior n) (hn : p*x < n)
    (hl : Q p x ≤ b) (hr : IsPrime r) (hs : IsPrime s) (ho : r ≠ 2 ∨ s ≠ 2)
    (hd : 1 < d) (hi : x < r*d) (ht : r*d ≤ x+w)
    (hu : x ≤ s*d) (hv : r*s*d ≤ p*x) : False := by
  have hx := h.start
  have hg := h.every_divisor hi ht (by omega : 0 < d)
    (lt_index hr.large (by omega)) (Nat.dvd_mul_left d r)
  have hh := ha r s d ⟨hr,hs,ho⟩ hd (by omega)
  have hk := Nat.mul_le_mul hh (term_mono hu)
  rw [quot,←Nat.mul_assoc] at hk
  have hu' := Nat.mul_le_mul_right (a x) hl
  rw [quot] at hu'
  have hc := (hk.trans (term_mono hv)).trans hu'
  have he := Nat.le_of_mul_le_mul_right hc (positive (by omega))
  have hj := Nat.mul_le_mul_right (a d) he
  rw [quot] at hj
  have := term_mono hi.le
  omega

theorem Miss.no_odd_factor (h : Miss n p x w b) (ha : Prior n) (hn : p*x < n)
    (hl : Q p x ≤ b) (hr : IsPrime r) (ho : r ≠ 2) (hd : 1 < d)
    (hi : x < r*d) (ht : r*d ≤ x+w) (hv : r*(r*d) ≤ p*x) : False := by
  exact h.grid_exclusion ha hn hl hr hr (.inl ho) hd hi ht hi.le
    (by rwa [Nat.mul_assoc])

theorem Miss.no_first_factor (h : Miss n p x w b) (ha : Prior n) (hn : p*x < n)
    (hl : Q p x ≤ b) (hr : IsPrime r) (ho : r ≠ 2) (hd : 1 < d)
    (hi : x+1=r*d) (hp : r < p) : False := by
  have hr' := hr.large
  have hh := Nat.mul_le_mul_right x (show r+1 ≤ p by omega)
  have hu := lt_index hd (by omega : 0 < r)
  rw [Nat.mul_comm d] at hu
  rw [Nat.add_mul,Nat.one_mul] at hh
  have ht := h.cutoff
  exact h.no_odd_factor ha hn hl hr ho hd (by omega) (by omega)
    (by rw [←hi,Nat.mul_add,Nat.mul_one];omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.grid_exclusion
#print axioms A211384Rounding.LastFall.Miss.no_odd_factor
#print axioms A211384Rounding.LastFall.Miss.no_first_factor
