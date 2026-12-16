import A211384SuperTripleMain

/-!
# Multiplicative certificates using prime scales at most seven
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

abbrev Listed (p q : ℕ) : Prop :=
  (p,q) ∈ ([(2,3),(2,11),(3,5),(5,7),(11,13),(11,17),(11,19),(11,37),
    (11,113),(11,257),(19,37)] : List (ℕ × ℕ))

namespace Chart

structure Row where
  s : ℕ
  u : ℕ
  k : ℕ

structure Sheet where
  gap : ℕ
  rows : List Row

def front (p q : ℕ) (c : Sheet) : List ℕ :=
  [c.gap,2*(p*q),1,2*(p*q),1] ++ c.rows.map (fun u => u.s*u.k) ++
    c.rows.map (fun u => u.u*u.k)

def back (p q : ℕ) (c : Sheet) : List ℕ :=
  [2*c.gap+1,p,q,p,q] ++ c.rows.map (fun u => u.s*u.u*u.k) ++
    c.rows.map (fun u => u.k)

def good (p q : ℕ) (u : Row) :=
  u.s.Prime ∧ u.u.Prime ∧ (u.s≠2 ∨ u.u≠2) ∧ u.s≤7 ∧ u.u≤7 ∧
    0<u.k ∧ u.s*u.u*u.k<2*(p*q)

def valid (p q : ℕ) (c : Sheet) :=
  0<p ∧ 0<q ∧ 0<c.gap ∧ 2*c.gap+1<2*(p*q) ∧ (∀ u∈c.rows, good p q u) ∧
    List.Forall₂ (fun i j => j ≤ i) ((front p q c).insertionSort (· ≤ ·))
      ((back p q c).insertionSort (· ≤ ·))

def total (t B r : ℕ) (l : List ℕ) :=
  (l.map (fun i => W t B (i*r))).prod

theorem total_mono (hb : 0<B) {l m : List ℕ} (h : List.Forall₂ (fun i j => j ≤ i) l m) :
    total t B r m ≤ total t B r l := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih =>
    exact Nat.mul_le_mul (wmono hb (Nat.mul_le_mul_right _ h)) ih

theorem compare (hb : 0<B) {c : Sheet} (hc : valid p q c) :
    total t B r (back p q c) ≤ total t B r (front p q c) := by
  have h₁ := List.perm_insertionSort (· ≤ ·) (back p q c)
  have h₂ := List.perm_insertionSort (· ≤ ·) (front p q c)
  have h₃ := total_mono (r:=r) (t:=t) hb hc.2.2.2.2.2
  unfold total at h₃ ⊢
  rwa [(h₁.map _).prod_eq,(h₂.map _).prod_eq] at h₃

end Chart
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Chart.compare
