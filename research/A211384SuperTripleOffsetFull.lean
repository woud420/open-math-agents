import A211384SuperTripleOffsetOrdered

/-!
# Power savings in the second input in either order
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem cross (k : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, 2≤x → x≤y → y^k*a x ≤ x^(2*k)*a y := by
  filter_upwards [endpoint k] with y h x hx hxy
  have h₁ : y^k*a x ≤ (2*x)^k*a y := by
    rcases hxy.eq_or_lt with h₀|h₀
    · subst y
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    exact (h x (by omega) h₀).le
  rw [pow_mul]
  exact h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by rw [sq];exact Nat.mul_le_mul_right _ hx) _))

theorem full_product (hv : 0<v) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, 2≤x → 2≤y → (v+1)*(x*y) ≤ v*n →
      y^k * (a x^2 * a y) < a n^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cross k)
  filter_upwards [ordered hv k,ordered hv (2*k),
      eventually_gt_atTop (N^k * (a N^2 * a N))] with n h h' hn x y hx hy he
  rcases le_total y x with hu|hu
  · exact h x y hy hu he
  by_cases hl : N≤y
  · have hs := h' y x hx hu (by rwa [mul_comm y x])
    calc
      _ = (y^k*a x)*(a x*a y) := by ring
      _ ≤ (x^(2*k)*a y)*(a x*a y) := Nat.mul_le_mul_right _ (hN y hl x hx hu)
      _ < _ := by convert hs using 1;ring
  have hg := increasing.monotone (by omega : y≤N)
  have ht := increasing.monotone (by omega : x≤N)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hg)).trans_lt
      (hn.trans_le ((increasing.id_le _).trans (Nat.le_self_pow (by decide) _)))

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.cross
#print axioms SuperGrowth.Triple.Offset.full_product
