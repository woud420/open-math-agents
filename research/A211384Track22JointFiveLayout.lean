import A211384Track22FiveGaps

/-!
# Counting low doubling intervals above an index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FiveEnough (b A j x : Nat) :=
  ∃ l : List Nat, j≤l.length ∧ l.Pairwise (fun i k => 2*i≤k) ∧
    ∀ i∈l, x≤4*i ∧ i≤A ∧ Q 2 i≤b

def FiveSpaced (l : List Nat) :=
  l.Pairwise (fun i k => 2*i≤k ∨ 2*k≤i)

structure FiveLayout (b p A B C D E : Nat) : Prop where
  main : FiveSpaced [A,B,C,D,E,B/p,C/p,D/p,E/p]
  bounds : ∀ i ∈ [A,B,C,D,E,B/p,C/p,D/p,E/p], 1<i ∧ i≤A ∧ Q 2 i≤b
  extra : p%3=1 → FiveSpaced [A,B,C,D,E,B/p,C/p,D/p,E/p,(A-1)/3] ∧ Q 2 ((A-1)/3)≤b
  more : p%3=2 → ∃ w x y z, FiveSpaced [A,B,C,D,E,B/p,C/p,D/p,E/p,w,x,y,z] ∧
    B/p≤4*w ∧ C/p≤4*x ∧ D/p≤4*y ∧ E/p≤4*z ∧
    (∀ i∈[w,x,y,z],1<i ∧ i≤A ∧ Q 2 i≤b)

variable {l : List Nat} {A : Nat}

theorem FiveSpaced.enough (hl : FiveSpaced l) (hs : j≤l.length)
    (h : ∀ i∈l, x≤4*i ∧ i≤A ∧ Q 2 i≤b) : FiveEnough b A j x := by
  let le (i k : Nat) := decide (i≤k)
  refine ⟨l.mergeSort le,by rwa [List.length_mergeSort],?_,
    fun i hi => h i (List.mem_mergeSort.mp hi)⟩
  have hv : ∀ i k m, le i k=true → le k m=true → le i m=true := by
    simp only [le,decide_eq_true_eq];intros;omega
  have ht : ∀ i k, (le i k || le k i)=true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  have ho := List.pairwise_mergeSort hv ht l
  simp only [le,decide_eq_true_eq] at ho
  have hs' := (List.Pairwise.perm hl (List.mergeSort_perm l le).symm (fun h => h.symm))
  exact (hs'.and ho).imp (by intros;omega)

theorem FiveEnough.fewer (h : FiveEnough b A j x) (hl : i≤j) :
    FiveEnough b A i x := by
  obtain ⟨l,hs,hh,hf⟩ := h
  exact ⟨l,Nat.le_trans hl hs,hh,hf⟩

theorem FiveEnough.below (h : FiveEnough b A j x) (hl : y≤x) :
    FiveEnough b A j y := by
  obtain ⟨l,hs,hh,hf⟩ := h
  exact ⟨l,hs,hh,fun i hi => ⟨Nat.le_trans hl (hf _ hi).1,(hf _ hi).2⟩⟩

end A211384Rounding
#print axioms A211384Rounding.FiveSpaced.enough
#print axioms A211384Rounding.FiveEnough.fewer
#print axioms A211384Rounding.FiveEnough.below
