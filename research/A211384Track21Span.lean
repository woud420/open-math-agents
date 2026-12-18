import A211384Track21Strict

/-!
# Growth over intervals with ratio eight to seven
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
open A211384Reflect19
variable {l V s : ℕ}

def spanRows (lo top : ℕ) : List ℕ → Bool
  | [] => decide (top<lo)
  | v::tail => decide (0<lo ∧ lo≤5000000 ∧ 0<v ∧ v≤5000000 ∧
      0<readTerm v ∧ 2*readTerm v≤lowerTerm lo) &&
      spanRows ((8*(v+1)+6)/7) top tail

theorem spanRows_sound {lo top : ℕ} {xs : List ℕ} (hc : spanRows lo top xs=true)
    (hl : lo≤y) (hu : y≤top) (hx : 8*x≤7*y) : 2*a x≤a y := by
  induction xs generalizing lo with
  | nil => have := of_decide_eq_true (show decide (top<lo)=true from hc); omega
  | cons v tail ih =>
    rw [spanRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆⟩ := hc
    by_cases h : x≤v
    · rw [readTerm_eq h₂ h₃ h₄.ne'] at h₅
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans
        (h₅.trans ((lowerTerm_le h₀ h₁).trans (increasing.monotone hl)))
    apply ih h₆
    omega

theorem span_eight (hl : 1165710≤y) (hu : y≤5000000)
    (hx : 8*x≤7*y) : 2*a x≤a y :=
  spanRows_sound (xs:=[1165709,1332239,1515359,1702469,1945649,2222219,
    2479619,2822500,3119000,3511000,4012000,4516000]) (by decide +kernel) hl hu hx

end A211384Track20
#print axioms A211384Track20.spanRows_sound
#print axioms A211384Track20.span_eight
