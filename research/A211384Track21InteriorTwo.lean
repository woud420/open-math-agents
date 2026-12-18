import A211384Track21Size

/-!
# A strict increase in the doubling quotient through 2500000

The check uses only 31 intervals. On each interval [i,j] it suffices
to bound a(2j)² by a(i) times a common multiple of verified terms at
divisors of one number m≤4i. This includes m above the term table.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

open A211384GreedyTable.Fifth A211384Bit19
set_option maxHeartbeats 240000000

def doubleBlocks (i u : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => decide (u≤ i)
  | (j,m,ds)::xs => decide (0< i ∧ i≤5000000 ∧ 0<2*j ∧ 2*j≤5000000 ∧
      0< m ∧ m≤4*i ∧ (∀ x ∈ ds, 0< x ∧ x≤5000000 ∧ x∣m) ∧
      0<readTerm i ∧ 0<readTerm (2*j) ∧ readTerm (2*j)^2<readTerm i*jointRead ds) &&
      doubleBlocks j u xs

theorem doubleBlocks_sound {xs : List (ℕ × ℕ × List ℕ)}
    (h : doubleBlocks i u xs=true) (hi : i< d) (hu : d≤u) :
    mult 2 d< mult 2 (2*d) := by
  induction xs generalizing i with
  | nil =>
    have := of_decide_eq_true (show decide (u≤ i)=true from h)
    omega
  | cons x xs ih =>
    obtain ⟨j,m,ds⟩ := x
    rw [doubleBlocks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩,h⟩ := h
    by_cases hj : d≤j
    · have h₁₀ := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h₉)
      have h₁₁ := (Nat.le_of_dvd (pos _ h₄) (jointRead_dvd h₆ h₁₀)).trans
        (increasing.monotone (h₅.trans (Nat.mul_le_mul_left 4 hi.le)))
      rw [readTerm_eq h₀ h₁ h₇.ne',readTerm_eq h₂ h₃ h₈.ne'] at h₉
      have h₁₂ := (Nat.pow_le_pow_left (increasing.monotone (Nat.mul_le_mul_left 2 hj)) 2).trans_lt
        (h₉.trans_le (Nat.mul_le_mul (increasing.monotone hi.le) h₁₁))
      rw [sq,show 4*d=2*(2*d) by ring,mult_eq 2 (2*d),←mul_assoc] at h₁₂
      have h₁₃ := Nat.lt_of_mul_lt_mul_right h₁₂
      rw [mult_eq 2 d,mul_comm (a d)] at h₁₃
      exact Nat.lt_of_mul_lt_mul_right h₁₃
    exact ih h (by omega)

theorem strict_two_twice (hd : 105000< d) (hu : d≤2500000) :
    mult 2 d< mult 2 (2*d) :=
  doubleBlocks_sound (xs:=[
    (115000,420000,[420000]),
    (131500,460000,[460000]),
    (146500,526000,[526000]),
    (179500,586000,[586000]),
    (188000,718000,[718000]),
    (221000,752000,[752000]),
    (246000,884000,[884000]),
    (275000,984000,[984000]),
    (324000,1100000,[1100000]),
    (363500,1296000,[1296000]),
    (396000,1454000,[1454000]),
    (463500,1584000,[1584000]),
    (510500,1854000,[1854000]),
    (570500,2042000,[2042000]),
    (582500,2282000,[2282000]),
    (676000,2330000,[2330000]),
    (740000,2704000,[2704000]),
    (828000,2960000,[2960000]),
    (939000,3312000,[3312000]),
    (1111000,3756000,[3756000]),
    (1193000,4444000,[4444000]),
    (1250000,4772000,[4772000]),
    (1424000,5000000,[5000000]),
    (1540500,5460000,[2730000,1820000,1092000,780000,420000]),
    (1724500,6090000,[3045000,2030000,1218000,870000,210000]),
    (1822000,6825000,[3412500,2275000,1365000,975000,525000]),
    (1936500,7245000,[3622500,2415000,1449000,1035000,315000]),
    (2077000,7695000,[3847500,2565000,1539000,405000]),
    (2252000,7980000,[3990000,2660000,1596000,1140000,420000]),
    (2344500,8925000,[4462500,2975000,1785000,1275000,525000]),
    (2500000,9345000,[4672500,3115000,1869000,1335000])])
    (by decide +kernel) hd hu

end A211384Track20
#print axioms A211384Track20.doubleBlocks_sound
#print axioms A211384Track20.strict_two_twice
