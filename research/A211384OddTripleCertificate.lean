import A211384OddTripleBinaryDensity

/-!
# Verifying certificates for weighted quotient comparisons
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset


namespace Certificate

structure Chart where
  num : ℕ
  gap : ℕ
  rows : List Entry

def left (q : ℕ) (c : Chart) :=
  [c.gap] ++ List.replicate c.num 31 ++ List.replicate c.num (124*q) ++
    c.rows.map (fun u => u.s*u.w) ++ c.rows.map (fun u => u.t*u.w)

def right (q : ℕ) (c : Chart) :=
  [2*c.gap+1] ++ List.replicate c.num 64 ++ List.replicate c.num (32*q) ++
    c.rows.map (fun u => u.s*u.t*u.w) ++ c.rows.map (fun u => u.w)

def valid (q : ℕ) (c : Chart) :=
  c.num≤6 ∧ c.rows.length≤15 ∧ 13≤c.gap ∧ c.gap≤1424 ∧
  (∀ u∈c.rows, (u.s=2 ∨ u.s=3) ∧ u.t.Prime ∧ ¬2∣u.t ∧ u.t≤2*q+1 ∧
    13≤u.w ∧ u.s*u.t*u.w<124*q) ∧
  List.Forall₂ (fun x y => y≤x) ((left q c).insertionSort (· ≤ ·)) ((right q c).insertionSort (· ≤ ·))

noncomputable def total (d : ℕ) (l : List ℕ) : ℝ :=
  (l.map (fun x => W (x*d))).sum

theorem total_mono (hd : 0<d) {l m : List ℕ}
    (hl : ∀ x∈m, 0<x) (h : List.Forall₂ (fun x y => y≤x) l m) :
    total d m ≤ total d l := by
  induction h with
  | nil => exact le_rfl
  | @cons x y l m h _ ih =>
    have hy := hl y List.mem_cons_self
    apply add_le_add
    · exact W_mono (Nat.mul_pos hy hd) (Nat.mul_le_mul_right _ h)
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem compare (hd : 0<d) {c : Chart} (hc : valid q c) (hq : 0<q) :
    total d (right q c) ≤ total d (left q c) := by
  have hr : ∀ x∈right q c, 0<x := by
    intro x hx
    simp only [right,List.mem_append,List.mem_singleton,List.mem_replicate,List.mem_map] at hx
    rcases hx with (((((h|h)|h)|h)|h))
    · omega
    · omega
    · omega
    · obtain ⟨u,hu,rfl⟩ := h
      obtain ⟨hs,ht,_,_,hw,_⟩ := hc.2.2.2.2.1 u hu
      exact Nat.mul_pos (Nat.mul_pos (by omega) ht.pos) (by omega)
    obtain ⟨u,hu,rfl⟩ := h
    have := (hc.2.2.2.2.1 u hu).2.2.2.2.1
    omega
  have h₁ := List.perm_insertionSort (· ≤ ·) (right q c)
  have h₂ := List.perm_insertionSort (· ≤ ·) (left q c)
  have h₃ := total_mono hd (fun x hx => hr x (h₁.mem_iff.mp hx)) hc.2.2.2.2.2
  unfold total at h₃ ⊢
  rwa [(h₁.map _).sum_eq,(h₂.map _).sum_eq] at h₃

end Certificate
end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Certificate.compare
