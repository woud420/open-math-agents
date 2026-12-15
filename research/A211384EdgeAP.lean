import A211384EdgeAvoid
import A211384ScaleLucas

/-!
# Checking triples of primes that exclude the quotient seven
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global.Lucas

abbrev Triple := Witness × Witness × Witness

def valid (w : Witness) := step [] w.1 w.2.1 w.2.2.1 w.2.2.2

theorem valid_prime {w : Witness} (h : valid w = true) : w.1.Prime :=
  A211384Global.Lucas.step_sound (l:=[]) (by simp [Certified]) h

def grid (lo hi : ℕ) : List Triple → Bool
  | [] => decide (hi ≤ lo)
  | (r,s,t)::tail =>
    valid r && valid s && valid t &&
    decide (lo < r.1 ∧ r.1 < s.1 ∧ s.1 < t.1 ∧ 3*t.1+2 ≤ 4*lo ∧ t.1%16=11) &&
    grid r.1 hi tail

def Interior (m : ℕ) := ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧
  m < r ∧ r < s ∧ s < t ∧ 3*t ≤ 4*m-2 ∧ t%16=11

theorem grid_sound {lo hi m : ℕ} {L : List Triple}
    (hc : grid lo hi L=true) (hl : lo ≤ m) (hu : m < hi) : Interior m := by
  induction L generalizing lo with
  | nil => have := of_decide_eq_true (show decide (hi ≤ lo)=true from hc); omega
  | cons v L ih =>
    obtain ⟨r,s,t⟩ := v
    simp only [grid,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hr,hs⟩,ht⟩,_,h₁,h₂,h₃,h₄⟩,htail⟩ := hc
    by_cases h : m < r.1
    · exact ⟨_,_,_,valid_prime hr,valid_prime hs,valid_prime ht,h,h₁,h₂,by omega,h₄⟩
    exact ih htail (by omega)

theorem interior_excludes {m N : ℕ} (hm : 13 ≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hn : 4*m-2 < N) (he : ¬Earlier N) (h : Interior m) :
    9 ≤ mult 2 m ∧ 12 ≤ mult 3 m := by
  obtain ⟨r,s,t,hr,hs,ht,h₀,h₁,h₂,h₃,h₄⟩ := h
  have h₅ : mult 2 m ≠ 7 := fun h' =>
    few_ap hm ha hw h' hn he r s t hr hs ht h₀ h₁ h₂ h₃ h₄
  have h₆ := (seven_floor hm ha hw hn he).1
  have h₇ := (half_facts hm ha).2.2.1
  obtain ⟨_,_,_⟩ := triple_between hm ha hw
  omega

end A211384Edge
#print axioms A211384Edge.grid_sound
#print axioms A211384Edge.interior_excludes
