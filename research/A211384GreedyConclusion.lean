import A211384GreedyBaseLists
import A211384GreedyLocalDescent

/-!
# Finite form of the conjecture and the minimal counterexample
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def Claim := ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (a n = a (n - 1) + 1 ↔ n = 10 ∨ n = 25)

theorem exceptions {n : ℕ} (h : n=10 ∨ n=25) : a n=a (n-1)+1 := by
  rcases h with rfl|rfl <;> decide +kernel

theorem iff_no_bad : Claim ↔ ∀ n, ¬Bad n := by
  constructor
  · rintro h n ⟨hl,hp,h₁,h₂,hu⟩
    exact ((h n hl hp).mp hu).elim h₁ h₂
  intro h n hl hp
  refine ⟨fun hu => ?_,exceptions⟩
  by_contra! hn
  exact h n ⟨hl,hp,hn.1,hn.2,hu⟩

theorem finite_claim (n : ℕ) (hn : n≤5000000) (hl : 1<n) (hp : ¬n.Prime) :
    a n=a (n-1)+1 ↔ n=10 ∨ n=25 := by
  refine ⟨fun hu => ?_,exceptions⟩
  by_contra! h
  exact bounded n hn ⟨hl,hp,h.1,h.2,hu⟩

structure Minimal (n : ℕ) : Prop where
  bad : Bad n
  first : ¬Earlier n
  large : 5000000<n

theorem least_of_failure (h : ¬Claim) : ∃ n, Minimal n := by
  classical
  rw [iff_no_bad] at h
  push Not at h
  have hu := Nat.find_spec h
  exact ⟨Nat.find h,hu,fun ⟨_,hi,he⟩ => Nat.find_min h hi he,
    lt_of_not_ge fun he => bounded _ he hu⟩

theorem descent_iff : Claim ↔ ∀ n, 5000000<n → Bad n → Earlier n := by
  refine ⟨fun h n _ hn => False.elim (iff_no_bad.mp h n hn),fun h => ?_⟩
  by_contra hn
  obtain ⟨n,hm⟩ := least_of_failure hn
  exact hm.first (h n hm.large hm.bad)

#print axioms finite_claim
#print axioms least_of_failure
#print axioms descent_iff
end A211384GreedyTable.Fifth
