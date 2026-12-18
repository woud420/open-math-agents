import A211384Track20WidthKeep

/-!
# Strict comparison of doubling quotients through 2500000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384GreedyTable

/-- Above the direct table use the last certified multiple of 500. -/
def lowerTerm (n : ℕ) : ℕ :=
  if n≤2500000 then table5 n
  else if n≤4000000 then seed ((n-2000000)/500)
  else seed5 ((n-4000000)/500)

theorem lowerTerm_le {n : ℕ} (hn : 0<n) (hu : n≤5000000) :
    lowerTerm n ≤ a n := by
  unfold lowerTerm
  split
  next h => exact (table_eq n hn h).le
  split
  next h =>
    rw [seed_eq _ (by omega)]
    exact increasing.monotone (by omega)
  rw [seed5_eq _ (by omega)]
  exact increasing.monotone (by omega)

def strictRows (k v u l m : ℕ) : List ℕ → Bool
  | [] => decide (m<l)
  | j::tail => decide (0<l ∧ l≤j ∧ j≤2500000 ∧ 0<k*l ∧ k*l≤5000000 ∧
      table5 (k*v)*table5 j<lowerTerm (k*l)*table5 u) &&
      strictRows k v u (j+1) m tail

theorem strictRows_sound {l : ℕ} {xs : List ℕ} (hc : strictRows k v u l m xs=true)
    (hk : 0<k*v) (hv : k*v≤2500000) (hu : 0<u) (hh : u≤2500000)
    (hl : l≤y) (hm : y≤ m) :
    a (k*v)*a y<a (k*y)*a u := by
  induction xs generalizing l with
  | nil => have := of_decide_eq_true (show decide (m<l)=true from hc);omega
  | cons j tail ih =>
    rw [strictRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hj,hj',hr,hs,ht⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [table_eq _ hk hv,table_eq j (by omega) hj',table_eq _ hu hh] at ht
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans_lt (ht.trans_le
        (Nat.mul_le_mul_right _ ((lowerTerm_le hr hs).trans
          (increasing.monotone (Nat.mul_le_mul_left k hl)))))
    exact ih hc (by omega)

def strictOuter (k r m u : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => decide (m<r*u)
  | (v,js)::tail => decide (0<u ∧ u≤v ∧ u≤2500000 ∧ 0<k*v ∧ k*v≤2500000) &&
      strictRows k v u (r*u) m js && strictOuter k r m (v+1) tail

theorem strictOuter_sound {xs : List (ℕ × List ℕ)} (hc : strictOuter k r m u xs=true)
    (hl : u≤z) (hr : r*z≤y) (hm : y≤ m) (_hy : 0<y) :
    mult k z< mult k y := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (m<r*u)=true from hc)
    have := Nat.mul_le_mul_left r hl
    omega
  | cons w tail ih =>
    obtain ⟨v,js⟩ := w
    simp only [strictOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hu,hu',hu₀,hv,hv'⟩,hc₁⟩,hc⟩ := hc
    by_cases h : z≤v
    · have ht := strictRows_sound hc₁ hv hv' hu hu₀ ((Nat.mul_le_mul_left r hl).trans hr) hm
      have hs := (Nat.mul_le_mul_right (a y) (increasing.monotone (Nat.mul_le_mul_left k h))).trans_lt
        (ht.trans_le (Nat.mul_le_mul_left _ (increasing.monotone hl)))
      rw [mult_eq k z,mult_eq k y,mul_right_comm (mult k y)] at hs
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hs)
    exact ih hc (by omega)


set_option maxHeartbeats 100000000 in
theorem strict_row_2 (hz : 8645≤z) (hl : 3*z≤y) (hy : y≤2500000) :
    mult 2 z< mult 2 y :=
  strictOuter_sound (xs:=[
    (10417, [31439, 35489, 52415, 69629, 104939, 144899, 232049, 440219, 755819, 1381379, 2500000]),
    (12712, [34319, 35489, 47735, 64169, 95759, 143219, 232049, 376739, 675989, 1160249, 2222219,
      2500000]),
    (15773, [46409, 57539, 86999, 113819, 164723, 263339, 445829, 755819, 1375289, 2479619,
      2500000]),
    (18179, [52415, 55691, 69767, 86909, 109889, 144899, 227759, 360821, 550619, 937649, 1635899,
      2500000]),
    (23531, [68999, 81899, 106889, 143219, 222299, 339149, 542879, 937649, 1635899, 2500000]),
    (29233, [81899, 106649, 143219, 222299, 338099, 532265, 934919, 1531529, 2500000]),
    (35374, [105819, 142229, 210209, 303029, 464099, 754907, 1332239, 2341919, 2500000]),
    (45721, [113519, 123479, 144899, 180599, 230723, 324869, 464099, 727319, 1141139, 1878491,
      2500000]),
    (56400, [175559, 210209, 263339, 361529, 492659, 754907, 1165289, 1904759, 2500000]),
    (71621, [203939, 248975, 338099, 457709, 678299, 1033031, 1656269, 2500000]),
    (97973, [232049, 263339, 326039, 442889, 634439, 937649, 1480919, 2386019, 2500000]),
    (120437, [347927, 376739, 463319, 554189, 727319, 1021019, 1531529, 2341919, 2500000]),
    (152845, [376739, 451439, 545159, 727319, 990989, 1515359, 2341919, 2500000]),
    (203518, [495689, 550619, 678299, 805349, 1033031, 1480919, 2289419, 2500000]),
    (260689, [727319, 805349, 937649, 1141139, 1480919, 2096219, 2500000]),
    (329336, [937649, 1130879, 1381379, 1891259, 2500000]),
    (422328, [1141139, 1165709, 1374449, 1656269, 1946489, 2500000]),
    (529345, [1480919, 1875299, 2341919, 2500000]),
    (670088, [1878491, 2302649, 2500000]),
    (778918, [2341919, 2500000]),
    (833333, [2500000])])
    (by decide +kernel) (show 8645≤z from hz) hl hy (by omega)

end A211384Track20
#print axioms A211384Track20.strict_row_2
