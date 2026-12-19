import A211384Track22JointManySliceCount

/-!
# Arithmetic separation supplies the full deletion layout
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

theorem ManyData.layout (h : ManyData b p A l) : ManyLayout b p A l := by
  refine ⟨h.bound,h.order,?_⟩
  intro i j x hx ha hi hj _
  have hv := h.slice_size ha hi hj
  rcases h.loss with hw|⟨hp,e,f,hw,he⟩|⟨hp,e,hw,he⟩
  · right
    obtain ⟨s,hs,ht⟩ := h.slice_wide hw (List.Sublist.refl (manySlice p A l x)) (by simp)
    refine ⟨fun hp _=>h.slice_enough hx ?_,s,hs,by omega⟩
    have := h.first_extra ha hp
    omega
  · left
    have h₁ := h.first_extra ha hp
    have h₂ := h.four_extra e f x he
    let F := fun i=>decide (i≠e ∧ i≠p*e)
    have h₃ := many_loss_count (h.slice_nodup x) [e,p*e] (f:=F) (by simp [F];intros;omega)
    simp only [List.length_cons,List.length_nil] at h₃
    obtain ⟨s,hs,ht⟩ := h.slice_wide hw
      (List.filter_sublist (l:=manySlice p A l x) (p:=F))
      (fun _ hh=>of_decide_eq_true (List.mem_filter.mp hh).2)
    simp only [manyLoss,manyExtra,hp,if_true]
    exact ⟨fun _=>h.slice_enough hx (by omega),s,hs,by omega⟩
  left
  have h₁ := h.pair_extra x he
  let F := fun i=>decide (i≠p*e)
  have h₂ := many_loss_count (h.slice_nodup x) [p*e] (f:=F) (by simp [F])
  simp only [List.length_cons,List.length_nil] at h₂
  obtain ⟨s,hs,ht⟩ := h.slice_wide hw
    (List.filter_sublist (l:=manySlice p A l x) (p:=F))
    (fun _ hh=>of_decide_eq_true (List.mem_filter.mp hh).2)
  simp only [manyLoss,manyExtra,hp,show ¬(2:Nat)=1 by decide,if_false]
  exact ⟨fun _=>h.slice_enough hx (by omega),s,hs,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.ManyData.layout
