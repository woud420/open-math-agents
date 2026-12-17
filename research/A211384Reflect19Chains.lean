import A211384Reflect19Power

/-!
# A weighted inequality for incomparable denominators

Let D be a list of positive integers forming an antichain under divisibility.
A chain meets D at most once.  Thus a weighted cover by chains bounds the
sum over D of the total weight carried by each denominator.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

abbrev Chain := List ℕ × ℕ

def Incomparable (i j : ℕ) : Prop := ¬ i∣j ∧ ¬ j∣i

def IsChain (c : Chain) : Prop := ∀ i∈c.1, ∀ j∈c.1, i∣j ∨ j∣i

def price (d : ℕ) (c : Chain) : ℕ := if d∈c.1 then c.2 else 0

def rates (C : List Chain) (d : ℕ) : ℕ := (C.map (price d)).sum

private theorem free {c : Chain} {D : List ℕ}
    (h : ∀ j∈D, j∉c.1) : (D.map (fun j => price j c)).sum = 0 := by
  induction D with
  | nil => rfl
  | cons j D ih =>
    have h₀ := h j List.mem_cons_self
    have h₁ := ih (List.forall_mem_of_forall_mem_cons h)
    rw [List.map_cons,List.sum_cons,h₁,price,if_neg h₀,add_zero]

private theorem single {c : Chain} {D : List ℕ}
    (hc : IsChain c) (h : D.Pairwise Incomparable) :
    (D.map (fun j => price j c)).sum ≤ c.2 := by
  induction D with
  | nil => exact Nat.zero_le _
  | cons j D ih =>
    rw [List.map_cons,List.sum_cons,price]
    obtain ⟨hh,hd⟩ := List.pairwise_cons.mp h
    by_cases hj : j∈c.1
    · have hf : ∀ i∈D, i∉c.1 := by
        intro i hi hi'
        exact (hh i hi).2 ((hc j hj i hi').resolve_left (hh i hi).1)
      rw [if_pos hj,free hf,add_zero]
    rw [if_neg hj,zero_add]
    exact ih hd

theorem chain_bound {C : List Chain} {D : List ℕ}
    (hc : ∀ c∈C, IsChain c) (h : D.Pairwise Incomparable) :
    (D.map (rates C)).sum ≤ (C.map Prod.snd).sum := by
  induction C with
  | nil =>
    induction D with
    | nil => exact le_rfl
    | cons j D ih =>
      rw [List.map_cons,List.sum_cons,show rates [] j=0 by rfl,zero_add]
      exact ih (List.pairwise_cons.mp h).2
  | cons c C ih =>
    have he : rates (c::C) = fun d => price d c + rates C d := by
      funext d
      simp [rates]
    rw [he,List.sum_map_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (single (hc c List.mem_cons_self) h)
      (ih (List.forall_mem_of_forall_mem_cons hc))

def checkChain (c : Chain) : Bool :=
  c.1.all (fun i => c.1.all (fun j => decide (i∣j ∨ j∣i)))

theorem chain_check {C : List Chain} (h : C.all checkChain = true) :
    ∀ c∈C, IsChain c := by
  intro c hc i hi j hj
  have hh := List.all_eq_true.mp h c hc
  unfold checkChain at hh
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh i hi) j hj)

end A211384Reflect19
#print axioms A211384Reflect19.chain_bound
#print axioms A211384Reflect19.chain_check
