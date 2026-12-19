import A211384Track22JointManyTotal

/-!
# The low centers needed for any number of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def manyCount (p : Nat) (l : List Nat) (x : Nat) :=
  (l.filter (fun i => decide (x≤p*i))).length

def manyExtra (p i j : Nat) := if p%3=1 then max 1 (i+j-3) else j

def manyLoss (p : Nat) := if p%3=1 then 2 else 1

/-- The parameter m selects the budget according to the available centers. -/
structure ManyLayout (b p A : Nat) (l : List Nat) (m : Nat := p) : Prop where
  bound : ∀ r ∈ l, 10^10≤r ∧ p*r≤A
  order : l.Pairwise (fun x y => y≤x)
  centers : ∀ i j x, 10^10≤x → x≤A → i≤manyCount p l x → j≤manyCount 1 l x → j<i →
    ((i≤30 → FiveEnough b A (min 11 (i+j+1+manyExtra m i j)) x) ∧
    ∃ s, ManyCenters b A (x/10) s ∧ i+j+1-manyLoss m≤s.length) ∨
    ((m%3=1 → i≤2 → FiveEnough b A (i+j+2) x) ∧
    ∃ s, ManyCenters b A (x/10) s ∧ i+j+1≤s.length)

theorem many_count_size {l : List Nat} : manyCount p l x≤l.length := List.length_filter_le ..

end A211384Rounding
#print axioms A211384Rounding.many_count_size
