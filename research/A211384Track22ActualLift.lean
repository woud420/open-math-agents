import A211384Track22ActualBarrier
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A loss bound that counts each step only once
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- The unscaled jumps alone bound how many quotient levels can be lost. -/
def total (p y u w : ℕ) := ∑ k ∈ Finset.range w, budget p (y-k) u

theorem exact_sum (p y u w : ℕ) :
    min u (Q p y) + ∑ k ∈ Finset.range w, change p y u k = roof p y u w := by
  induction w with
  | zero => simp [roof]
  | succ w ih =>
    rw [Finset.sum_range_succ,←Nat.add_assoc,ih,change_eq]

theorem sum_bound (hp : 0 < p) (hw : w+1 < y) :
    roof p y u w ≤ Q p y + total p y u w := by
  induction w with
  | zero =>
    unfold total
    rw [Finset.range_zero,Finset.sum_empty,Nat.add_zero]
    exact min_le_right ..
  | succ w ih =>
    have hg := ih (by omega)
    have hs := change_bound (u:=u) hp (show w+2 < y by omega)
    rw [←change_eq]
    unfold total at hg ⊢
    rw [Finset.sum_range_succ,←Nat.add_assoc]
    exact Nat.add_le_add hg hs

theorem late_bound (hp : 0 < p) (hw : w+1 < y) (hl : y-w ≤ t)
    (hr : t ≤ y) (hh : u ≤ Q p t) : u ≤ Q p y + total p y u w := by
  have hb := sum_bound (u:=u) hp hw
  rwa [roof_top (by omega) hl hr hh] at hb

/-- The last projection of any high value sets the left end of the sum. -/
theorem late_multiple (h : Prior (p*y)) (hp : IsPrime p) (hx : 1 < x)
    (hd : 0 < d) (ho : p ≠ 2 ∨ ¬2 ∣ d) (hy : d*x < y) (hc : u ≤ Q p x) :
    u ≤ Q p y + total p y u (y-d*x) := by
  have hh := hp.large
  have hs := h.scale hp hx hd ho (Nat.mul_lt_mul_of_pos_left hy (by omega))
  have := Nat.le_mul_of_pos_left x hd
  exact late_bound (by omega) (by omega) (by omega) hy.le (hc.trans hs)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.exact_sum
#print axioms A211384Rounding.LastFall.sum_bound
#print axioms A211384Rounding.LastFall.late_bound
#print axioms A211384Rounding.LastFall.late_multiple
