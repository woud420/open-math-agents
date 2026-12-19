import A211384Track22JointManySliceBounds

/-!
# Counting the additional one-residue endpoints in both rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l s : List Nat}

theorem ManyRowData.first_extra (h : ManyRowData b p A l) (ha : x≤A) (hp : p%3=1) :
    1≤(manyOnes (manySlice p A l x)).length := by
  apply List.length_pos_of_mem (a:=A)
  exact many_ones_mem.mpr ⟨many_slice_mem.mpr ⟨many_rows_first ..,ha⟩,h.first hp⟩

theorem ManyRowData.four_extra (h : ManyRowData b p A l) (e f x : Nat)
    (he : ∀ i∈manyRows p A l, i≠e → i≠p*e → i≠f → i≠p*f → i%3=1) :
    (manySlice p A l x).length≤(manyOnes (manySlice p A l x)).length+4 := by
  apply many_loss_count (h.slice_nodup x) [e,p*e,f,p*f]
  intro i hi hf
  have := he i (many_slice_mem.mp hi).1
  have hh : i%3≠1 := by simpa using hf
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem many_pair_extra (hp : 1<p) (x : Nat) (h : ∀ i∈l, i%3=1 ∨ (p*i)%3=1) :
    manyCount 1 l x ≤
      ((l.map (p*·)).filter (fun i=>decide (i%3=1) && decide (x≤i))).length +
      (l.filter (fun i=>decide (i%3=1) && decide (x≤i))).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    have hh := ih hl
    have := Nat.le_mul_of_pos_left i (by omega : 0<p)
    simp only [manyCount,Nat.one_mul,List.map_cons,List.filter_cons,
      Bool.and_eq_true,decide_eq_true_eq] at hh ⊢
    split <;> split <;> split <;> try simp only [List.length_cons]
    all_goals omega

theorem ManyRowData.pair_extra (h : ManyRowData b p A l) (x : Nat)
    (he : ∀ i∈l, i%3=1 ∨ (p*i)%3=1) :
    manyCount 1 l x≤(manyOnes (manySlice p A l x)).length := by
  rw [manyOnes,manySlice,List.filter_filter,manyRows,List.filter_cons]
  have hv := many_pair_extra h.large x he
  split
  · rw [List.length_cons,List.filter_append,List.length_append]
    exact Nat.le_succ_of_le hv
  rw [List.filter_append,List.length_append]
  exact hv

end A211384Rounding
#print axioms A211384Rounding.ManyRowData.first_extra
#print axioms A211384Rounding.ManyRowData.four_extra
#print axioms A211384Rounding.many_pair_extra
#print axioms A211384Rounding.ManyRowData.pair_extra
