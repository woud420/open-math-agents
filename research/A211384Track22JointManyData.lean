import A211384Track22JointManyLayout

/-!
# Arithmetic data for two rows of deletion centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def manyRows (p A : Nat) (l : List Nat) := A::(l.map (p*·) ++ l)

def ManyWide (s : List Nat) (f : Nat → Prop) :=
  ∀ i∈s, ∀ j∈s, f i → f j → i<j → 9*i≤2*j

structure ManyRowData (b p A : Nat) (l : List Nat) : Prop where
  large : 1<p
  bound : ∀ i∈l, 10^10≤i ∧ p*i≤A
  order : l.Pairwise (fun i j=>j≤i)
  nodup : (manyRows p A l).Nodup
  low : ∀ i∈manyRows p A l, Q 2 i≤b
  spaced : ∀ i∈manyRows p A l, ∀ j∈manyRows p A l, i<j → 2*i≤j
  extra : ∀ i∈manyRows p A l, i%3=1 → Q 2 ((i-1)/3)≤b
  separate : ∀ i∈manyRows p A l, ∀ j∈manyRows p A l, j%3=1 →
    2*i≤(j-1)/3 ∨ 2*((j-1)/3)≤i
  first : p%3=1 → A%3=1

structure ManyData (b p A : Nat) (l : List Nat) : Prop extends ManyRowData b p A l where
  loss : ManyWide (manyRows p A l) (fun _=>True) ∨
    (p%3=1 ∧ ∃ e f, ManyWide (manyRows p A l) (fun i=>i≠e ∧ i≠p*e) ∧
      ∀ i∈manyRows p A l, i≠e → i≠p*e → i≠f → i≠p*f → i%3=1) ∨
    (p%3=2 ∧ ∃ e, ManyWide (manyRows p A l) (fun i=>i≠p*e) ∧
      ∀ i∈l, i%3=1 ∨ (p*i)%3=1)

theorem many_rows_first (p A : Nat) (l : List Nat) : A∈manyRows p A l := List.mem_cons_self ..

end A211384Rounding
#print axioms A211384Rounding.many_rows_first
