import A211384Track22JointManyShift

/-!
# Weighted logarithmic lengths by endpoint rank
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

def manySum (r p k : Nat) (l : List Nat) (x : Nat) :=
  match l with
  | [] => 0
  | i::s => (manyBudget p (k+1)-manyBudget p k)*(min x (r*i)).log2 +
      manySum r p (k+1) s x

theorem many_sum_equal (p k : Nat) (hf : ∀ i∈l, min x (r*i)=min y (r*i)) :
    manySum r p k l x=manySum r p k l y := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hf
    rw [manySum.eq_2,manySum.eq_2,ha,ih _ hb]

theorem many_sum_same (p k : Nat) (hf : ∀ i∈l, x≤r*i) (hg : ∀ i∈l, x≤t*i) :
    manySum r p k l x=manySum t p k l x := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hf
    obtain ⟨hc,hd⟩ := List.forall_mem_cons.mp hg
    rw [manySum.eq_2,manySum.eq_2,Nat.min_eq_left ha,Nat.min_eq_left hc,ih _ hb hd]

theorem many_count_zero (h : ∀ i∈l, r*i<y) : manyCount r l y=0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    have := ih hb
    simp only [manyCount,List.filter_cons,decide_eq_true_eq,Nat.not_le.mpr ha,if_false] at this ⊢
    exact this

theorem ManyGap.sum (p : Nat) (h : ManyGap r l x y) (hx : 0<x) (hy : x≤y)
    (hl : k+l.length≤30) (hs : l.Pairwise (fun a b=>b≤a)) :
    manySum r p k l y=manySum r p k l x+
      (manyBudget p (k+manyCount r l y)-manyBudget p k)*(y.log2-x.log2) := by
  induction l generalizing k with
  | nil => simp [manySum,manyCount]
  | cons i l ih =>
    rw [List.length_cons] at hl
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    obtain ⟨ho,ht⟩ := List.pairwise_cons.mp hs
    by_cases hu : y≤r*i
    · have hv := ih hb (k:=k+1) (by omega) ht
      have he : manyCount r (i::l) y=manyCount r l y+1 := by
        simp only [manyCount,List.filter_cons,decide_eq_true_eq,hu,if_true,List.length_cons]
      have hk := many_count_size (p:=r) (l:=l) (x:=y)
      have h₁ := many_budget_le p (i:=k+1) (j:=k) (by omega) (by omega)
      have h₂ := many_budget_le p (i:=k+1+manyCount r l y) (j:=k+1) (by omega) (by omega)
      have he' : manyBudget p (k+(manyCount r l y+1))-manyBudget p k=
          (manyBudget p (k+1)-manyBudget p k)+(manyBudget p (k+1+manyCount r l y)-manyBudget p (k+1)) := by
        rw [show k+(manyCount r l y+1)=k+1+manyCount r l y by omega]
        omega
      have hw : (manyBudget p (k+1)-manyBudget p k)*y.log2 =
          (manyBudget p (k+1)-manyBudget p k)*x.log2+
          (manyBudget p (k+1)-manyBudget p k)*(y.log2-x.log2) := by
        rw [←Nat.mul_add,Nat.add_sub_of_le (five_log_mono hx hy)]
      rw [manySum.eq_2,manySum.eq_2,Nat.min_eq_left hu,Nat.min_eq_left (Nat.le_trans hy hu),
        he,he',Nat.add_mul,hv,hw]
      ac_rfl
    have hv : ∀ j∈i::l, r*j≤r*i := List.forall_mem_cons.mpr
      ⟨Nat.le_refl _,fun j hj=>Nat.mul_le_mul_left _ (ho j hj)⟩
    have hz := many_count_zero (fun j hj=>Nat.lt_of_le_of_lt (hv j hj) (Nat.lt_of_not_ge hu))
    rw [hz,Nat.add_zero,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    apply many_sum_equal
    intro j hj
    have := hv j hj
    have := ha.resolve_right hu
    rw [Nat.min_eq_right (by omega : r*j≤x),Nat.min_eq_right (by omega : r*j≤y)]

end A211384Rounding
#print axioms A211384Rounding.many_sum_equal
#print axioms A211384Rounding.many_sum_same
#print axioms A211384Rounding.many_count_zero
#print axioms A211384Rounding.ManyGap.sum
