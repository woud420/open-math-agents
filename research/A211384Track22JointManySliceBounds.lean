import A211384Track22JointManySlice

/-!
# Low centers from a spaced slice and its available thirds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l s : List Nat}

theorem ManyRowData.slice_enough (h : ManyRowData b p A l) (hx : 10^10≤x)
    (hc : k≤(manySlice p A l x).length+(manyOnes (manySlice p A l x)).length) :
    FiveEnough b A k x := by
  apply (h.full_space x).enough (by rwa [List.length_append,List.length_map])
  intro i hi
  rcases List.mem_append.mp hi with he|he
  · have ht := many_slice_mem.mp he
    exact ⟨by omega,h.slice_high he,h.low i ht.1⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  obtain ⟨hj',ho⟩ := many_ones_mem.mp hj
  have ht := many_slice_mem.mp hj'
  have hh := h.slice_high hj'
  exact ⟨by omega,by omega,h.extra _ ht.1 ho⟩

theorem ManyRowData.slice_wide (h : ManyRowData b p A l)
    {f : Nat → Prop} (hf : ManyWide (manyRows p A l) f)
    (hs : s.Sublist (manySlice p A l x)) (ht : ∀ i∈s, f i) :
    ∃ u, ManyCenters b A (x/10) u ∧ u.length=s.length := by
  let le (i j : Nat) := decide (i≤j)
  have hv : ∀ i k m, le i k=true → le k m=true → le i m=true := by
    simp only [le,decide_eq_true_eq];intros;omega
  have hp : ∀ i k, (le i k || le k i)=true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  have ho := List.pairwise_mergeSort hv hp s
  simp only [le,decide_eq_true_eq] at ho
  have hn : (s.mergeSort le).Nodup :=
    ((h.slice_nodup x).sublist hs).perm (List.mergeSort_perm s le).symm
  have hw : ∀ i∈s.mergeSort le, i∈manySlice p A l x ∧ f i :=
    fun i hi=>⟨hs.subset (List.mem_mergeSort.mp hi),ht i (List.mem_mergeSort.mp hi)⟩
  refine ⟨s.mergeSort le,⟨?_,?_⟩,List.length_mergeSort _⟩
  · apply List.Pairwise.imp_of_mem _ (ho.and (List.nodup_iff_pairwise_ne.mp hn))
    intro i j hi hj he
    exact hf _ (many_slice_mem.mp (hw i hi).1).1 _ (many_slice_mem.mp (hw j hj).1).1
      (hw i hi).2 (hw j hj).2 (by omega)
  intro i hi
  have ht := (hw i hi).1
  have hz := many_slice_mem.mp ht
  exact ⟨by omega,h.slice_high ht,h.low i hz.1⟩

theorem many_loss_count (hn : s.Nodup) (z : List Nat) {f : Nat → Bool}
    (hf : ∀ i∈s, f i = false → i∈z) :
    s.length≤(s.filter f).length+z.length := by
  have hh : (s.filter (fun i=>!(f i))).length≤z.length := by
    apply (hn.sublist List.filter_sublist).length_le_of_subset
    intro i hi
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hi
    exact hf i h₁ (by simpa using h₂)
  have he : s.length=(s.filter f).length+(s.filter (fun i=>!(f i))).length := by
    clear hh hf hn
    induction s with
    | nil => rfl
    | cons i s ih =>
      cases hi : f i <;> simp only [List.filter_cons,hi,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega
  omega

end A211384Rounding
#print axioms A211384Rounding.ManyRowData.slice_enough
#print axioms A211384Rounding.ManyRowData.slice_wide
#print axioms A211384Rounding.many_loss_count
