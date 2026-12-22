import A211384Track22ActualPath
import A211384Track22ActualSpike

/-!
# Comparison of disjoint blocks of power ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem lower_run (b r k u : ℕ) (h : ∀ j, r ≤ j → j < r+k → u ≤ R b j) :
    u^k * a (b^r) ≤ a (b^(r+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul (h (r+k) (by omega) (by omega))
      (ih fun j hj hh => h j hj (by omega))).trans_eq (R_eq ..)

theorem upper_run (b r k u : ℕ) (h : ∀ j, r ≤ j → j < r+k → R b j ≤ u) :
    a (b^(r+k)) ≤ u^k * a (b^r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,←Nat.add_assoc r k 1,←R_eq b (r+k)]
    exact Nat.mul_le_mul (h (r+k) (by omega) (by omega))
      (ih fun j hj hh => h j hj (by omega))

theorem late_low (hb : 1 < b) (hl : 1 ≤ l)
    (hx : b^l ≤ x) (hy : b^r ≤ y) (hy' : y < b^(r+1))
    (hc : c*a x < u^(l-1)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ j, r < j ∧ j < l+r ∧ R b j < u := by
  apply Classical.byContradiction
  intro h
  have ha := lower_run b (r+1) (l-1) u fun j hj hh =>
    Nat.le_of_not_lt fun hu => h ⟨j,by omega,by omega,hu⟩
  rw [show r+1+(l-1) = l+r by omega,Nat.pow_add b l r] at ha
  have ht := (Nat.mul_lt_mul_of_pos_right hc (positive
    (lt_of_lt_of_le (Nat.pow_pos (show 0 < b by omega)) hy))).trans_le
    (Nat.mul_le_mul_left _ (term_mono hy'.le))
  exact hs.not_gt ((ht.trans_le ha).trans_le (term_mono (Nat.mul_le_mul hx hy)))

theorem largest (b : ℕ) (hl : i ≤ l) :
    ∃ k, i ≤ k ∧ k ≤ l ∧ ∀ t, i ≤ t → t ≤ l → R b t ≤ R b k := by
  induction l with
  | zero => exact ⟨0,hl,le_rfl,fun t _ ht => by rw [show t=0 by omega]⟩
  | succ l ih =>
    by_cases hh : i = l+1
    · exact ⟨i,le_rfl,hl,fun t ht hu => by rw [show t=i by omega]⟩
    obtain ⟨k,hk,hk',ha⟩ := ih (by omega)
    rcases le_total (R b k) (R b (l+1)) with hc|hc
    · refine ⟨l+1,hl,le_rfl,fun t ht hu => ?_⟩
      by_cases he : t = l+1
      · rw [he]
      exact (ha t ht (by omega)).trans hc
    refine ⟨k,hk,by omega,fun t ht hu => ?_⟩
    by_cases he : t = l+1
    · rw [he]; exact hc
    exact ha t ht (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.lower_run
#print axioms A211384Rounding.LastFall.upper_run
#print axioms A211384Rounding.LastFall.late_low
#print axioms A211384Rounding.LastFall.largest
