import A211384GreedyConclusion

/-!
# Exclude divisors common to two earlier indices by reading the half table
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

abbrev Pair := ℕ × ℕ
abbrev Clues := Pair × Pair × Pair

def conflict (d h e : ℕ) (w : Pair) : Bool :=
  0<w.1 && w.1≤2500000 && 0<w.2 && w.2≤2500000 &&
  d^h%w.1==0 && (d^e-1)%w.2==0 && (table5 w.1).gcd (table5 w.2) != 1

theorem conflict_sound {d h e n : ℕ} {w : Pair} (hc : conflict d h e w=true)
    (hx : d^h∣n) (hy : d^e-1∣n-1) (hu : Bad n) : False := by
  simp only [conflict,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hl'⟩,hr⟩,hr'⟩,hi⟩,hj⟩,hg⟩ := hc
  rw [table_eq _ hl hl',table_eq _ hr hr'] at hg
  have h : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  exact hg (((h.of_dvd_left (term_dvd ((Nat.dvd_of_mod_eq_zero hi).trans hx))).of_dvd_right
    (term_dvd ((Nat.dvd_of_mod_eq_zero hj).trans hy))).gcd_eq_one)

def gate (d : ℕ) (w : Clues) : Bool :=
  if d%2=0 then
    if d≤2236 ∧ d≠822 ∧ d≠1998 then conflict d 4 2 w.1
    else conflict d 4 4 w.1
  else
    conflict d 2 2 w.1 && conflict d 3 3 w.2.1 &&
      (d==3481 || conflict d 5 1 w.2.2)

def scanGates (f : ℕ → Clues) (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scanGates f s i && (let d := s+i
    d<2 || prime d || gate d (f d))

theorem scan_append {f : ℕ → Clues} {s m k : ℕ}
    (h : scanGates f s m=true) (h' : scanGates f (s+m) k=true) :
    scanGates f s (m+k)=true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [scanGates,Bool.and_eq_true] at h'
    rw [Nat.add_succ,scanGates,ih h'.1,←Nat.add_assoc s m k,h'.2];rfl

theorem scan_at {f : ℕ → Clues} {d i : ℕ} (h : scanGates f 0 i=true)
    (hd : 2≤d) (hb : d < i) (hc : ¬d.Prime) (hu : d≤5000000) : gate d (f d)=true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [scanGates,Bool.and_eq_true] at h
    by_cases heq : i=d
    · subst i
      have h' := h.2
      simp only [zero_add,Bool.or_eq_true,decide_eq_true_eq,prime_iff hu] at h'
      exact h'.resolve_left (by rintro (h|h);omega;exact hc h)
    exact ih h.1 (by omega)

#print axioms conflict_sound
#print axioms scan_at
end A211384GreedyTable.Fifth
