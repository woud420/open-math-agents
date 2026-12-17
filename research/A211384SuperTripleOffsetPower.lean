import A211384Super

/-!
# Growth beats every fixed power of the index ratio uniformly above two
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem iterate {y : ℕ} (hy : 0<y) (hx : y≤x)
    (h : ∀ i, y≤ i → 3*i≤x → 3^k*a i<a (3*i)) :
    x^k*a y ≤ (3*y)^k*a x := by
  by_cases hh : 3*y≤x
  · have hi := iterate (by omega : 0<3*y) hh (fun i hi => h i (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^k by positivity)
    calc
      _ = x^k*(3^k*a y) := by rw [mul_left_comm]
      _ ≤ x^k*a (3*y) := Nat.mul_le_mul_left _ (h y le_rfl hh).le
      _ ≤ _ := hi.trans_eq (by rw [mul_pow 3 (3*y),mul_assoc])
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (increasing.monotone hx)
termination_by x-y
decreasing_by omega

theorem scaled (C k : ℕ) (hv : 0<v) (hu : 2*v<u) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, u*y≤v*x → C*x^k*a y < y^k*a x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (above_two (3^k) 3 1 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    above_two (C*9^k) u v hv hu,above_two (C*9^k) 3 1 (by decide) (by decide)]
    with y hy hy' h h' x hx
  by_cases hb : 3*y≤x
  · have h₀ := h' (3*y) (by omega)
    have h₁ := iterate (k:=k) (by omega : 0<3*y) hb
      (fun i hi _ => hN i (by omega) (3*i) (by omega))
    have hx₀ : 0<x := by omega
    apply Nat.lt_of_mul_lt_mul_left (a:=9^k)
    calc
      _ = x^k*(C*9^k*a y) := by ring
      _ < x^k*a (3*y) := Nat.mul_lt_mul_of_pos_left h₀ (by positivity)
      _ ≤ _ := h₁.trans_eq (by rw [show 3*(3*y)=9*y by omega,mul_pow,mul_assoc])
  have ht := h x hx
  calc
    _ ≤ C*(9*y)^k*a y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = y^k*(C*9^k*a y) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left ht (by positivity)

theorem uniform (C k : ℕ) (hv : 0<v) (hu : 2*v<u) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 0<y → u*y≤v*x → C*x^k*a y < y^k*a x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (scaled C k hv hu)
  filter_upwards [superpolynomial (k+1),eventually_ge_atTop (C*a N)] with x hs hx y hy h
  by_cases he : N≤y
  · exact hN y he x h
  have ht := (Nat.mul_le_mul_left C (increasing.monotone (show y≤N by omega))).trans hx
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right (x^k) ht).trans_lt (by
    rw [←pow_succ']
    exact hs.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.iterate
#print axioms SuperGrowth.Triple.Offset.scaled
#print axioms SuperGrowth.Triple.Offset.uniform
