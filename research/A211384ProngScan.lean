import A211384ProngNinth

/-!
# A finite divisibility obstruction using only the two earlier terms
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

open A211384GreedyTable.Fifth

set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

def skip (j : ℕ) : Bool := (table5 j+2) % (table5 (2*j)/table5 j - 1) != 0

def segment (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => segment s i && skip (s+i)

theorem segment_add {s u v : ℕ} (h : segment s u=true) (h' : segment (s+u) v=true) :
    segment s (u+v)=true := by
  induction v with
  | zero => exact h
  | succ v ih =>
    rw [segment,Bool.and_eq_true] at h'
    rw [Nat.add_succ,segment,ih h'.1,←Nat.add_assoc s u v,h'.2];rfl

theorem not_factor {s u j : ℕ} (h : segment s u=true) (hl : s≤j) (hr : j<s+u)
    (hj : 0<j) (hj' : j≤1250000) : ¬(mult 2 j-1)∣a j+2 := by
  have he : skip j=true := by
    induction u with
    | zero => omega
    | succ u ih =>
      rw [segment,Bool.and_eq_true] at h
      rcases lt_or_eq_of_le (show j≤s+u by omega) with h'|h'
      · exact ih h.1 h'
      exact h'.symm ▸ h.2
  rw [skip,table_eq _ hj (by omega),table_eq _ (by omega) (by omega),bne_iff_ne] at he
  exact fun h' => he (Nat.mod_eq_zero_of_dvd h')

theorem segment5000 : segment 35 5000=true := by decide +kernel

#print axioms not_factor
#print axioms segment5000
end A211384Prong
