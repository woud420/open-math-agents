import A211384Track22FourBoundOneChain

/-!
# The extra thirds on the full upper row pay for losing two centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleSpecial.wide (f : SingleSpecial n b p A w s)
    (hl : ∀ i∈l, Removed p A i ∧ s∣i) :
    ∃ x y, ManyWide (manyRows p A l) (fun i=>i≠x ∧ i≠y) := by
  obtain ⟨r,q,hq⟩ := f.cover
  refine ⟨p*(A/r),p*(A/q),?_⟩
  intro i hi j hj ha _ hc
  apply Nat.le_of_not_gt
  intro hh
  obtain ⟨u,v,d,h,hd,he⟩ := f.link (single_member hl hi) (single_member hl hj) hc (by omega)
  have hv : A/v=d := by
    rw [hd.2.2.1,Nat.mul_div_cancel_left d (by have := hd.1.large;omega : 0<v)]
  rcases hq _ _ h with rfl|rfl <;> rw [hv] at ha <;> omega

theorem single_row_count (hl : ∀ i∈l, (p*i)%3=1) (x : Nat) :
    manyCount p l x≤(manyOnes (manySlice p A l x)).length := by
  have ht : ((l.map (p*·)).filter (fun i=>decide (i%3=1) && decide (x≤i))).length =
      manyCount p l x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨hi,hh⟩ := List.forall_mem_cons.mp hl
      have := ih hh
      simp only [manyCount,List.map_cons,List.filter_cons,hi,decide_true,Bool.true_and,
        decide_eq_true_eq] at this ⊢
      split <;> first | exact this | exact congrArg Nat.succ this
  rw [manyOnes,manySlice,List.filter_filter,manyRows,List.filter_cons]
  split
  · rw [List.length_cons,List.filter_append,List.length_append,ht];omega
  rw [List.filter_append,List.length_append,ht];omega

theorem SingleSpecial.layout (f : SingleSpecial n b p A w s) (h : ManyRowData c p A l)
    (hl : ∀ i∈l, Removed p A i ∧ s∣i) : ManyLayout c p A l 1 := by
  refine ⟨h.bound,h.order,?_⟩
  intro i j x hx ha hi hj he
  have hh := h.slice_size ha hi hj
  have ht : ∀ i∈l, (p*i)%3=1 := by
    intro i hi
    obtain ⟨⟨q,hq,hn,hg⟩,hs⟩ := hl i hi
    exact f.upper (q:=q) ⟨hq,hn,hg,hs⟩
  have hb := Nat.le_trans hi (single_row_count (A:=A) ht x)
  obtain ⟨u,v,hw⟩ := f.wide hl
  let F := fun i=>decide (i≠u ∧ i≠v)
  have h₃ := many_loss_count (h.slice_nodup x) [u,v] (f:=F) (by simp [F];intros;omega)
  simp only [List.length_cons,List.length_nil] at h₃
  obtain ⟨t,hs,hu⟩ := h.slice_wide hw
    (List.filter_sublist (l:=manySlice p A l x) (p:=F))
    (fun _ hh=>of_decide_eq_true (List.mem_filter.mp hh).2)
  left
  simp only [manyLoss,manyExtra,show (1:Nat)%3=1 by decide,if_true]
  exact ⟨fun _=>h.slice_enough hx (by omega),t,hs,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.SingleSpecial.wide
#print axioms A211384Rounding.single_row_count
#print axioms A211384Rounding.SingleSpecial.layout
