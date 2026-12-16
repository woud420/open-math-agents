import A211384UniversalClimb
import A211384UniversalTen

/-!
# A strict product inequality with one small factor

All terms with 1 ≤ x ≤ 1763 and xy ≤ 2^128 satisfy
a(x) a(y) < 2 a(xy). The other index is arbitrary in this range.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n y k t x P : ℕ}

private theorem small (hx : 1≤x) (hy : 1≤y) (hl : x≤3) : a x*a y < 2*a (x*y) := by
  have h₀ : a x < 2*x := by interval_cases x <;> decide
  rw [mult_eq,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (h₀.trans_le
    (Nat.mul_le_mul_left _ (mult_lower hy x))) (pos _ hy)

private theorem box (i j : ℕ) (hx : 4 ≤ x) (hxy : x≤y) (hi : x ≤ i) (hj : y ≤ j)
    (h : ∃ l, 1≤l ∧ l≤x*y ∧ l≤2500000 ∧ i≤2500000 ∧ j≤2500000 ∧
      table5 i*table5 j < 2*table5 l) : a x*a y < 2*a (x*y) := by
  obtain ⟨l,hl,hl',hl₁,hi₁,hj₁,h⟩ := h
  rw [table_eq _ (by omega) hi₁,table_eq _ (by omega) hj₁,table_eq _ hl hl₁] at h
  exact (Nat.mul_le_mul (increasing.monotone hi) (increasing.monotone hj)).trans_lt
    (h.trans_le (Nat.mul_le_mul_left _ (increasing.monotone hl')))

private theorem finite (hx : 4 ≤ x) (hxy : x≤y) (hy : y≤599) :
    a x*a y < 2*a (x*y) := by
  by_cases h0 : y≤48
  ·
    by_cases h1 : y≤13
    ·
      by_cases h2 : y≤7
      ·
        by_cases h3 : y≤5
        ·
          exact box 5 5 hx hxy (by omega) (by omega)
            ⟨16,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 4≤y),
              by decide,by decide,by decide,by decide +kernel⟩
        exact box 7 7 hx hxy (by omega) (by omega)
          ⟨24,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 6≤y),
            by decide,by decide,by decide,by decide +kernel⟩
      exact box 13 13 hx hxy (by omega) (by omega)
        ⟨32,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 8≤y),
          by decide,by decide,by decide,by decide +kernel⟩
    by_cases h2 : x≤13
    ·
      by_cases h3 : y≤25
      ·
        exact box 13 25 hx hxy (by omega) (by omega)
          ⟨56,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 14≤y),
            by decide,by decide,by decide,by decide +kernel⟩
      exact box 13 48 hx hxy (by omega) (by omega)
        ⟨104,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 26≤y),
          by decide,by decide,by decide,by decide +kernel⟩
    exact box 48 48 hx hxy (by omega) (by omega)
      ⟨196,by decide,Nat.mul_le_mul (by omega : 14≤x) (by omega : 14≤y),
        by decide,by decide,by decide,by decide +kernel⟩
  by_cases h1 : x≤48
  ·
    by_cases h2 : y≤171
    ·
      by_cases h3 : x≤13
      ·
        by_cases h4 : y≤91
        ·
          exact box 13 91 hx hxy (by omega) (by omega)
            ⟨196,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 49≤y),
              by decide,by decide,by decide,by decide +kernel⟩
        exact box 13 171 hx hxy (by omega) (by omega)
          ⟨368,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 92≤y),
            by decide,by decide,by decide,by decide +kernel⟩
      exact box 48 171 hx hxy (by omega) (by omega)
        ⟨686,by decide,Nat.mul_le_mul (by omega : 14≤x) (by omega : 49≤y),
          by decide,by decide,by decide,by decide +kernel⟩
    by_cases h3 : x≤13
    ·
      by_cases h4 : y≤320
      ·
        exact box 13 320 hx hxy (by omega) (by omega)
          ⟨688,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 172≤y),
            by decide,by decide,by decide,by decide +kernel⟩
      exact box 13 599 hx hxy (by omega) (by omega)
        ⟨1284,by decide,Nat.mul_le_mul (by omega : 4≤x) (by omega : 321≤y),
          by decide,by decide,by decide,by decide +kernel⟩
    exact box 48 599 hx hxy (by omega) (by omega)
      ⟨2408,by decide,Nat.mul_le_mul (by omega : 14≤x) (by omega : 172≤y),
        by decide,by decide,by decide,by decide +kernel⟩
  by_cases h2 : y≤171
  ·
    exact box 171 171 hx hxy (by omega) (by omega)
      ⟨2401,by decide,Nat.mul_le_mul (by omega : 49≤x) (by omega : 49≤y),
        by decide,by decide,by decide,by decide +kernel⟩
  exact box 599 599 hx hxy (by omega) (by omega)
    ⟨8428,by decide,Nat.mul_le_mul (by omega : 49≤x) (by omega : 172≤y),
      by decide,by decide,by decide,by decide +kernel⟩

theorem product_step (hx : 1 ≤ x) (hy : 600 ≤ y) (hu : x*y≤2^128)
    (j c r k : ℕ) (hr : x≤r) (hr' : r≤2500000) (hj : 0<j)
    (hc : c*a y ≤ a (j*y))
    (hk : 10^k*(j*y+1)≤3^k*(x*y+1)) (h : table5 r < P*(292^k*c)) :
    a x*a y < P*a (x*y) := by
  have hj' := Nat.le_mul_of_pos_left y hj
  have h₀ := climb (hy.trans hj') hu hk
  have h₁ := (Nat.mul_le_mul_left _ hc).trans h₀
  rw [table_eq _ (by omega) hr'] at h
  have h₂ := Nat.mul_lt_mul_of_pos_right ((increasing.monotone hr).trans_lt h) (pos _ (by omega : 0<y))
  rw [mul_assoc P,mul_assoc (292^k)] at h₂
  exact h₂.trans_le (Nat.mul_le_mul_left _ h₁)

private theorem tall (hx : 4≤x) (hy : 600≤y) (hu : x*y≤2^128) (hl : x≤1763) :
    a x*a y < 2*a (x*y) := by
  have h₀ : 1*a y≤a (1*y) := by simp
  have h₁ : 2*a y≤a (2*y) := by
    rw [mult_eq];exact Nat.mul_le_mul_right _ (mult_lower (by omega) _)
  have h₂ := (third hy ((Nat.le_mul_of_pos_left _ (show 0<x by omega)).trans hu)).le
  have h4 := Nat.mul_le_mul_right y (show 4≤x by omega)
  by_cases h11 : x≤11
  · exact product_step (by omega) hy hu 1 1 11 1 (by omega) (by decide) (by decide)
      h₀ (by omega) (by decide +kernel)
  have h12 := Nat.mul_le_mul_right y (show 12≤x by omega)
  by_cases h37 : x≤37
  · exact product_step (by omega) hy hu 1 1 37 2 (by omega) (by decide) (by decide)
      h₀ (by omega) (by decide +kernel)
  have h38 := Nat.mul_le_mul_right y (show 38≤x by omega)
  by_cases h123 : x≤123
  · exact product_step (by omega) hy hu 1 1 123 3 (by omega) (by decide) (by decide)
      h₀ (by omega) (by decide +kernel)
  have h124 := Nat.mul_le_mul_right y (show 124≤x by omega)
  by_cases h412 : x≤412
  · exact product_step (by omega) hy hu 1 1 412 4 (by omega) (by decide) (by decide)
      h₀ (by omega) (by decide +kernel)
  have h413 := Nat.mul_le_mul_right y (show 413≤x by omega)
  by_cases h823 : x≤823
  · exact product_step (by omega) hy hu 1 1 823 5 (by omega) (by decide) (by decide)
      h₀ (by omega) (by decide +kernel)
  have h824 := Nat.mul_le_mul_right y (show 824≤x by omega)
  by_cases h1235 : x≤1235
  · exact product_step (by omega) hy hu 2 2 1235 5 (by omega) (by decide) (by decide)
      h₁ (by omega) (by decide +kernel)
  have h1236 := Nat.mul_le_mul_right y (show 1236≤x by omega)
  by_cases h1374 : x≤1374
  · exact product_step (by omega) hy hu 3 20 1374 5 (by omega) (by decide) (by decide)
      h₂ (by omega) (by decide +kernel)
  have h1375 := Nat.mul_le_mul_right y (show 1375≤x by omega)
  exact product_step (by omega) hy hu 1 1 1763 6 (by omega) (by decide) (by decide)
    h₀ (by omega) (by decide +kernel)

theorem product (hx : 1≤x) (hy : 1≤y) (hu : x*y≤2^128) (hl : x≤1763) :
    a x*a y < 2*a (x*y) := by
  by_cases hx' : x≤3
  · exact small hx hy hx'
  by_cases hy' : y≤3
  · rw [mul_comm x y,mul_comm (a x)]
    exact small hy hx hy'
  by_cases h : 600≤y
  · exact tall (by omega) h hu hl
  rcases le_total x y with hh|hh
  · exact finite (by omega) hh (by omega)
  rw [mul_comm x y,mul_comm (a x)]
  rw [mul_comm x y] at hu
  by_cases h' : 600≤x
  · exact tall (by omega) h' hu (by omega)
  exact finite (by omega) hh (by omega)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.product
