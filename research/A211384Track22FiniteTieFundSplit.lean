import A211384Track22FiniteTieFundSparse

/-!
# Separating large deletion costs from the polynomial part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieSmallCost (x k : Nat) (f : Nat → Nat) (l : List Nat) :=
  l.filter (fun d=>decide (f d≤(x/d)^k))

def tieBigCost (x k : Nat) (f : Nat → Nat) (l : List Nat) :=
  l.filter (fun d=>decide ((x/d)^k<f d ∧ x≤d^3))

def tieTinyCost (x k : Nat) (f : Nat → Nat) (l : List Nat) :=
  l.filter (fun d=>decide ((x/d)^k<f d ∧ d^3<x))

theorem tie_split_cost (x k : Nat) (f : Nat → Nat) (l : List Nat) :
    (l.map f).prod=
    ((tieBigCost x k f l).map f).prod*((tieSmallCost x k f l).map f).prod*
      ((tieTinyCost x k f l).map f).prod := by
  unfold tieBigCost tieSmallCost tieTinyCost
  induction l with
  | nil => simp
  | cons d l ih =>
    by_cases he : f d≤(x/d)^k
    · simp only [List.filter_cons,he,decide_eq_true_eq,Nat.not_lt_of_ge he,
        false_and,↓reduceIte,List.map_cons,List.prod_cons,ih]
      ac_rfl
    by_cases hh : d^3<x
    · simp only [List.filter_cons,he,decide_eq_true_eq,Nat.lt_of_not_ge he,
        hh,Nat.not_le_of_gt hh,true_and,↓reduceIte,List.map_cons,List.prod_cons,ih]
      ac_rfl
    simp only [List.filter_cons,he,decide_eq_true_eq,Nat.lt_of_not_ge he,
      hh,Nat.le_of_not_gt hh,true_and,↓reduceIte,List.map_cons,List.prod_cons,ih]
    ac_rfl

theorem tie_tiny_cost (hx : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed 2 x d) (hf : ∀ d∈l, d^3<x) :
    l=[] ∨ ∃ d, l=[d] := by
  cases l with
  | nil => exact .inl rfl
  | cons d l =>
    cases l with
    | nil => exact .inr ⟨d,rfl⟩
    | cons i l =>
      have h₁ := List.Mem.head (a:=d) (i::l)
      have h₂ := List.Mem.tail d (List.Mem.head (a:=i) l)
      have h₃ := tie_tiny_unique hx (hl d h₁) (hl i h₂) (hf d h₁) (hf i h₂)
      have := (List.pairwise_cons.mp ho).1 i (.head _)
      omega

theorem tie_big_fee (f : Nat → Nat) (hl : ∀ d∈l, f d≤Q 2 d) :
    (l.map f).prod≤fee 2 l := by
  induction l with
  | nil => simp [fee_nil]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    rw [List.map_cons,List.prod_cons,fee_cons]
    exact Nat.mul_le_mul hd (ih ht)

end A211384Rounding
#print axioms A211384Rounding.tie_split_cost
#print axioms A211384Rounding.tie_tiny_cost
#print axioms A211384Rounding.tie_big_fee
