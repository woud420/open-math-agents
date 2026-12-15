import A211384EdgeFinite

/-!
# A uniform lower bound for each doubling quotient through 2500000
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

def sampleCover (δ c i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | j::tail =>
    decide (δ < 2*i ∧ i ≤ j ∧ j ≤ 2500000 ∧ readTerm j ≠ 0 ∧
        c*readTerm j < readTerm (2*i-δ)) && sampleCover δ c (j+1) top tail

theorem sampleCover_sound {δ i top c d : ℕ} {xs : List ℕ}
    (hc : sampleCover δ c i top xs=true) (hl : i ≤ d) (hu : d ≤ top) :
    c*a d < a (2*d-δ) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (top < i)=true from hc); omega
  | cons j xs ih =>
    rw [sampleCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hj,hv,hs⟩,hc⟩ := hc
    by_cases h : d ≤ j
    · rw [readTerm_eq (by omega) (by omega) hv,
        readTerm_eq (n:=2*i-δ) (by omega) (by omega) (by omega)] at hs
      exact (Nat.mul_le_mul_left c (increasing.monotone h)).trans_lt
        (hs.trans_le (increasing.monotone (by omega)))
    exact ih hc (by omega)

set_option maxHeartbeats 75000000 in
theorem initial_two {d : ℕ} (hl : 7 ≤ d) (hu : d ≤ 2500000) : 2*a d < a (2*d) :=
  sampleCover_sound (δ:=0) (xs:=[8,15,21,37,62,105,191,365,685,1259,2435,4559,9029,17289,
    34319,67259,123479,232049,464099,927359,1736250,2500000]) (by decide +kernel) hl hu

set_option maxHeartbeats 75000000 in
theorem initial_forty {d : ℕ} (hl : 155 ≤ d) (hu : d ≤ 2500000) : 40*a d < a (2*d) :=
  sampleCover_sound (δ:=0) (xs:=[173,194,251,309,387,549,745,1127,1719,2771,5285,8873,17289,
    34319,65939,123479,232049,464099,914939,1702250,2500000]) (by decide +kernel) hl hu

set_option maxHeartbeats 75000000 in
theorem initial_odd {d : ℕ} (hl : 200 ≤ d) (hu : d ≤ 2500000) : 40*a d < a (2*d-1) :=
  sampleCover_sound (δ:=1) (xs:=[253,309,385,545,725,1101,1703,2771,5285,8873,
    17289,34319,65939,123479,232049,457709,914939,1702251,2499751,2500000])
    (by decide +kernel) hl hu

end A211384Edge
#print axioms A211384Edge.initial_odd
#print axioms A211384Edge.sampleCover_sound
#print axioms A211384Edge.initial_two
#print axioms A211384Edge.initial_forty
