import A211384Track21Size

/-!
# Strict increase of the doubling quotient at a factor 3/2

The verification works in intervals of multiples of six. Common
multiples of earlier terms give the required lower bounds for terms
beyond the end of the table.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

open A211384GreedyTable.Fifth A211384Bit19
set_option maxHeartbeats 300000000

private def roundBlock (x : ℕ) : ℕ :=
  if x≤2500000 then x else 500*((x+499)/500)

private theorem roundBlock_ge (x : ℕ) : x≤roundBlock x := by
  unfold roundBlock
  split <;> omega

def fractionBlocks (i u : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => decide (u< i)
  | (j,m,ds)::xs => decide (0<6*i ∧ 6*i≤5000000 ∧
      0<roundBlock (9*j) ∧ roundBlock (9*j)≤5000000 ∧
      0<roundBlock (12*j) ∧ roundBlock (12*j)≤5000000 ∧
      0< m ∧ m≤18*i ∧ (∀ x ∈ ds, 0< x ∧ x≤5000000 ∧ x∣m) ∧
      0<readTerm (6*i) ∧ 0<readTerm (roundBlock (9*j)) ∧ 0<readTerm (roundBlock (12*j)) ∧
      readTerm (roundBlock (12*j))*readTerm (roundBlock (9*j))<readTerm (6*i)*jointRead ds) &&
      fractionBlocks (j+1) u xs

theorem fractionBlocks_sound {xs : List (ℕ × ℕ × List ℕ)}
    (h : fractionBlocks i u xs=true) (hi : i≤d) (hu : d≤u) :
    mult 2 (6*d)< mult 2 (9*d) := by
  induction xs generalizing i with
  | nil =>
    have := of_decide_eq_true (show decide (u< i)=true from h)
    omega
  | cons x xs ih =>
    obtain ⟨j,m,ds⟩ := x
    rw [fractionBlocks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩,h⟩ := h
    by_cases hj : d≤j
    · have h₁₃ := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h₁₂)
      have h₁₄ := (Nat.le_of_dvd (pos _ h₆) (jointRead_dvd h₈ h₁₃)).trans
        (increasing.monotone (h₇.trans (Nat.mul_le_mul_left 18 hi)))
      rw [readTerm_eq h₀ h₁ h₉.ne',readTerm_eq h₂ h₃ h₁₀.ne',readTerm_eq h₄ h₅ h₁₁.ne'] at h₁₂
      have h₁₅ := (Nat.mul_le_mul
        (increasing.monotone ((Nat.mul_le_mul_left 12 hj).trans (roundBlock_ge _)))
        (increasing.monotone ((Nat.mul_le_mul_left 9 hj).trans (roundBlock_ge _)))).trans_lt
        (h₁₂.trans_le (Nat.mul_le_mul (increasing.monotone (Nat.mul_le_mul_left 6 hi)) h₁₄))
      rw [show 12*d=2*(6*d) by ring,show 18*d=2*(9*d) by ring,mult_eq 2 (6*d),
        mult_eq 2 (9*d),mul_left_comm (a (6*d)),←mul_assoc] at h₁₅
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h₁₅)
    exact ih h (by omega)

theorem strict_two_fraction (hd : 17501≤d) (hu : d≤416666) :
    mult 2 (6*d)< mult 2 (9*d) :=
  fractionBlocks_sound (xs:=[
    (18302,315018,[315018]),
    (19337,329454,[329454]),
    (20747,348084,[348084]),
    (21944,373464,[373464]),
    (24447,395010,[395010]),
    (25783,440064,[440064]),
    (28284,464112,[464112]),
    (29991,509130,[509130]),
    (31394,539856,[539856]),
    (36096,565110,[565110]),
    (38674,649746,[649746]),
    (41307,696150,[696150]),
    (44089,743544,[743544]),
    (51479,793620,[793620]),
    (54739,926640,[926640]),
    (60372,985320,[985320]),
    (62929,1086714,[1086714]),
    (68162,1132740,[1132740]),
    (77732,1226934,[1226934]),
    (83979,1399194,[1399194]),
    (89483,1511640,[1511640]),
    (94239,1610712,[1610712]),
    (103879,1696320,[1696320]),
    (104183,1869840,[1869840]),
    (110109,1875312,[1875312]),
    (123024,1981980,[1981980]),
    (126793,2214450,[2214450]),
    (129523,2282292,[2282292]),
    (137059,2331432,[2331432]),
    (156274,2467080,[2467080]),
    (165549,2812500,[2812500]),
    (181766,2979500,[2979500]),
    (190784,3271500,[3271500]),
    (208366,3434000,[3434000]),
    (225791,3750500,[3750500]),
    (237375,4064000,[4064000]),
    (256125,4272500,[4272500]),
    (285611,4610000,[4610000]),
    (301055,5000000,[5000000]),
    (304333,5265000,[2632500,1755000,1053000,405000]),
    (316875,5460000,[2730000,1820000,1092000,420000,780000]),
    (323611,5460000,[2730000,1820000,1092000,420000,780000]),
    (344166,5775000,[2887500,1925000,1155000,525000,825000]),
    (374666,6090000,[3045000,2030000,1218000,870000,210000]),
    (380666,6435000,[3217500,2145000,1287000,585000,495000]),
    (382000,6825000,[3412500,2275000,1365000,975000,525000]),
    (382875,6825000,[3412500,2275000,1365000,975000,525000]),
    (384999,6636630,[3318315,2212210,1327326,948090,603330,510510,390390]),
    (390791,6930000,[3465000,2310000,1386000,990000,630000]),
    (402500,6930000,[3465000,2310000,1386000,990000,630000]),
    (416666,7245000,[3622500,2415000,1449000,1035000,315000])])
    (by decide +kernel) hd hu

end A211384Track20
#print axioms A211384Track20.fractionBlocks_sound
#print axioms A211384Track20.strict_two_fraction
