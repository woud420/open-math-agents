import A211384Track22Classes

/-!
# At most thirty-nine distinct large primes divide a low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

theorem combine_lengths (f g h : Nat → Bool)
    (hc : ∀ p∈l, f p=true ∨ g p=true ∨ h p=true) :
    l.length≤(l.filter f).length+(l.filter g).length+(l.filter h).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp hc
    have := ih ht
    simp only [List.filter_cons,List.length_cons]
    cases hf : f p <;> cases hg : g p <;> cases hj : h p <;>
      simp [hf,hg,hj] at hh ⊢ <;> omega

theorem GoodClasses.group_bound (h : GoodClasses x t) (hf : LargeFactors x t l)
    (hw : WideFactors x t) (ht : 4≤t) (hn : NoWide x t)
    (hk : k=2 ∨ k=7) (ho : ∀ p∈l, Group k p) : l.length≤18 := by
  cases l with
  | nil => simp
  | cons p l =>
    apply hf.nineteen hw ht hn (h.constant hf hk ho (List.mem_cons_self ..))
    rcases hk with rfl|rfl <;> rcases ho p (List.mem_cons_self ..) with he|he <;>
      rw [he] <;> decide

theorem GoodClasses.bound (h : GoodClasses x t) (hf : LargeFactors x t l)
    (hw : WideFactors x t) (ht : 4≤t) (hn : NoWide x t) : l.length≤39 := by
  classical
  let f := fun p => decide (Single p)
  let g := fun p => decide (Group 2 p)
  let j := fun p => decide (Group 7 p)
  have hh := combine_lengths (l:=l) f g j (fun p hp => by
    simpa only [f,g,j,decide_eq_true_eq] using h.single p (hf.2 p hp).1 (hf.2 p hp).2)
  have h₁ := h.inject (hf.filter f)
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have h₂ := h.group_bound (hf.filter g) hw ht hn (Or.inl rfl)
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have h₃ := h.group_bound (hf.filter j) hw ht hn (Or.inr rfl)
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  omega

theorem AboveTwo.thirty_nine (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → LargeFactors x t l → l.length≤39 := by
  obtain ⟨u,hu⟩ := hg.good_classes b
  obtain ⟨v,hv⟩ := hg.no_wide b
  obtain ⟨w,hw⟩ := hg.separation b
  let t := u+v+w+4
  refine ⟨t,?_⟩
  intro n x l h hf
  have hh : WideFactors x t := fun p q r hp hq hr hl =>
    hw n x h p q r hp hq hr (by unfold t at hl;omega)
  have hn : NoWide x t := fun p i j k a q r s hp hi hj hk ha hq hr hs hl =>
    hv n x h p i j k a q r s hp hi hj hk ha hq hr hs (by unfold t at hl;omega)
  exact (hu n x t h (by unfold t;omega)).bound hf hh (by unfold t;omega) hn

end A211384Rounding
#print axioms A211384Rounding.combine_lengths
#print axioms A211384Rounding.GoodClasses.bound
#print axioms A211384Rounding.AboveTwo.thirty_nine
