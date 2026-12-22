import A211384Track22ActualLate

/-!
# An upper bound on a late quotient from a small product
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem smallest (b : ℕ) (hl : i ≤ l) :
    ∃ k, i ≤ k ∧ k ≤ l ∧ ∀ t, i ≤ t → t ≤ l → R b k ≤ R b t := by
  induction l with
  | zero => exact ⟨0,hl,le_rfl,fun t _ ht => by rw [show t=0 by omega]⟩
  | succ l ih =>
    by_cases hh : i = l+1
    · exact ⟨i,le_rfl,hl,fun t ht hu => by rw [show t=i by omega]⟩
    obtain ⟨k,hk,hk',ha⟩ := ih (by omega)
    rcases le_total (R b (l+1)) (R b k) with hc|hc
    · refine ⟨l+1,hl,le_rfl,fun t ht hu => ?_⟩
      by_cases he : t = l+1
      · rw [he]
      exact hc.trans (ha t ht (by omega))
    refine ⟨k,hk,by omega,fun t ht hu => ?_⟩
    by_cases he : t = l+1
    · rw [he]; exact hc
    exact ha t ht (by omega)

theorem low_power (hb : 1 < b) (hl : 2 ≤ l) (hx : b^l ≤ x)
    (hy : b^r ≤ y) (hy' : y < b^(r+1)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ j, r < j ∧ j < l+r ∧ R b j^(l-1) < c*a x := by
  obtain ⟨j,hj,hj',hm⟩ := smallest b (show r+1 ≤ l+r-1 by omega)
  refine ⟨j,hj,by omega,?_⟩
  have ha := lower_run b (r+1) (l-1) (R b j) fun t ht hu => hm t ht (by omega)
  rw [show r+1+(l-1) = l+r by omega,Nat.pow_add b l r] at ha
  have ht := gap hy'.le
  have he := (Nat.mul_lt_mul_of_pos_left
    (show a y < a (b^(r+1)) by omega)
    (Nat.pow_pos (n:=l-1) (R_pos (by omega : 0 < b) j))).trans_le ha
  exact Nat.lt_of_mul_lt_mul_right ((he.trans_le (term_mono (Nat.mul_le_mul hx hy))).trans_le hs)

/-- At least one earlier ratio exceeds the low quotient. -/
theorem find_high (hi : 2 ≤ i) (hl : i ≤ l) (hx : x < b^(l+1))
    (h : u^(l-1) < c*a x) (hv : c*a (b^i) ≤ u^(i-2)) :
    ∃ k, i ≤ k ∧ k ≤ l ∧ u < R b k := by
  apply Classical.byContradiction
  intro he
  have ht := upper_run b i (l+1-i) u fun t ht hu =>
    Nat.le_of_not_lt fun hn => he ⟨t,ht,by omega,hn⟩
  rw [show i+(l+1-i) = l+1 by omega] at ht
  have hh := Nat.mul_le_mul_left c ((term_mono hx.le).trans ht)
  rw [Nat.mul_left_comm] at hh
  have hs := (h.trans_le hh).trans_le (Nat.mul_le_mul_left _ hv)
  rw [←Nat.pow_add,show l+1-i+(i-2)=l-1 by omega] at hs
  exact lt_irrefl _ hs

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.smallest
#print axioms A211384Rounding.LastFall.low_power
#print axioms A211384Rounding.LastFall.find_high
