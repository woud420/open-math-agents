import A211384Track22JointManyData

/-!
# Counting deletion endpoints above an arbitrary threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l s : List Nat}

def manySlice (p A : Nat) (l : List Nat) (x : Nat) :=
  (manyRows p A l).filter (fun i=>decide (x≤i))

def manyOnes (s : List Nat) := s.filter (fun i=>decide (i%3=1))

theorem many_slice_mem : i∈manySlice p A l x ↔ i∈manyRows p A l ∧ x≤i := by
  simp only [manySlice,List.mem_filter,decide_eq_true_eq]

theorem many_ones_mem : i∈manyOnes s ↔ i∈s ∧ i%3=1 := by
  simp only [manyOnes,List.mem_filter,decide_eq_true_eq]

theorem ManyRowData.slice_size (_h : ManyRowData b p A l)
    (ha : x≤A) (hi : i≤manyCount p l x) (hj : j≤manyCount 1 l x) :
    i+j+1≤(manySlice p A l x).length := by
  simp only [manySlice,manyRows,List.filter_cons,decide_eq_true_eq,ha,if_true,
    List.length_cons,List.filter_append,List.length_append,List.filter_map,List.length_map,
    Function.comp_def]
  simp only [manyCount,Nat.one_mul] at hi hj
  omega

theorem ManyRowData.slice_nodup (h : ManyRowData b p A l) (x : Nat) :
    (manySlice p A l x).Nodup :=
  h.nodup.sublist List.filter_sublist

theorem ManyRowData.slice_high (h : ManyRowData b p A l) (hi : i∈manySlice p A l x) : i≤A := by
  have hc := (many_slice_mem.mp hi).1
  rcases List.mem_cons.mp hc with he|he
  · exact Nat.le_of_eq he
  rcases List.mem_append.mp he with hf|hf
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact (h.bound _ hj).2
  exact Nat.le_trans (Nat.le_mul_of_pos_left i (by have := h.large;omega)) (h.bound _ hf).2

theorem ManyRowData.space (h : ManyRowData b p A l) (hi : i∈manySlice p A l x)
    (hj : j∈manySlice p A l x) (hne : i≠j) : 2*i≤j ∨ 2*j≤i := by
  have hi' := (many_slice_mem.mp hi).1
  have hj' := (many_slice_mem.mp hj).1
  rcases Nat.lt_or_gt_of_ne hne with ht|ht
  · exact .inl (h.spaced _ hi' _ hj' ht)
  exact .inr (h.spaced _ hj' _ hi' ht)

theorem ManyRowData.full_space (h : ManyRowData b p A l) (x : Nat) :
    FiveSpaced (manySlice p A l x ++ (manyOnes (manySlice p A l x)).map (fun i=>(i-1)/3)) := by
  rw [FiveSpaced,List.pairwise_append,List.pairwise_map]
  have ht := h.slice_nodup x
  have hs := ht.sublist (List.filter_sublist (p:=fun i=>decide (i%3=1)))
  refine ⟨List.Pairwise.imp_of_mem (fun hi hj he=>h.space hi hj he) ht,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ hs
    intro i j hi hj he
    have hi' := many_ones_mem.mp hi
    have hj' := many_ones_mem.mp hj
    have := h.space hi'.1 hj'.1 he
    omega
  intro i hi j hj
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
  have hr' := many_ones_mem.mp hr
  exact h.separate i (many_slice_mem.mp hi).1 r (many_slice_mem.mp hr'.1).1 hr'.2

end A211384Rounding
#print axioms A211384Rounding.many_slice_mem
#print axioms A211384Rounding.many_ones_mem
#print axioms A211384Rounding.ManyRowData.slice_size
#print axioms A211384Rounding.ManyRowData.slice_nodup
#print axioms A211384Rounding.ManyRowData.slice_high
#print axioms A211384Rounding.ManyRowData.space
#print axioms A211384Rounding.ManyRowData.full_space
