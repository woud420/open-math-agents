import A211384Track22JointManyPlan

/-!
# Closing the plan at the largest endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H f g : Nat} {l s e : List Nat}

def ManyAhead (r : Nat) (s e : List Nat) (x : Nat) :=
  ∀ i∈s, r*i≤x ∨ r*i∈e

theorem ManyAhead.finish (h : ManyAhead r s [] x) (y : Nat) : ManyGap r s x y :=
  fun i hi=>Or.inl ((h i hi).resolve_right List.not_mem_nil)

theorem ManyAhead.next (h : ManyAhead r s (y::e) x)
    (hs : ∀ i∈e, y≤i) (hy : x≤y) : ManyGap r s x y ∧ ManyAhead r s e y := by
  constructor
  · intro i hi
    rcases h i hi with he|he
    · exact Or.inl he
    rcases List.mem_cons.mp he with hu|hu
    · exact Or.inr (Nat.le_of_eq hu.symm)
    exact Or.inr (hs _ hu)
  intro i hi
  rcases h i hi with he|he
  · exact Or.inl (Nat.le_trans he hy)
  rcases List.mem_cons.mp he with hu|hu
  · exact Or.inl (Nat.le_of_eq hu)
  exact Or.inr hu

theorem ManyShort.walk (h : ManyShort b p A l s m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hi : ManyPlan p A (manyBase b (Q 2 d)) s x f g m)
    (ht : ManyAhead p s e x) (hs : ManyAhead 1 s e x)
    (he : e.Pairwise (fun a b=>a≤b)) (ha : ∀ y∈e, x≤y ∧ y≤A) :
    ∃ i j, ManyPlan p A (manyBase b (Q 2 d)) s A i j m ∧ j≤g+30*(e.length+1) := by
  induction e generalizing x f g with
  | nil => exact h.step hn hh hd hb hi (ht.finish A) (hs.finish A) hi.high (Nat.le_refl _)
  | cons y e ih =>
    obtain ⟨hy,hb'⟩ := List.forall_mem_cons.mp ha
    obtain ⟨ho,hw⟩ := List.pairwise_cons.mp he
    obtain ⟨ht₁,ht₂⟩ := ht.next ho hy.1
    obtain ⟨hs₁,hs₂⟩ := hs.next ho hy.1
    obtain ⟨i,j,hij,hj⟩ := h.step hn hh hd hb hi ht₁ hs₁ hy.1 hy.2
    obtain ⟨i',j',hij',hj'⟩ := ih hij ht₂ hs₂ hw (fun u hu=>⟨ho u hu,(hb' u hu).2⟩)
    exact ⟨i',j',hij',by rw [List.length_cons];omega⟩

theorem ManyShort.end_plan (h : ManyShort b p A l s m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (ha : 10^10≤A) :
    ∃ i j, ManyPlan p A (manyBase b (Q 2 d)) s A i j m ∧ j≤1830 := by
  let e := s++s.map (fun i=>p*i)
  let u := e.mergeSort (fun a b=>decide (a≤b))
  have h₁ : u.Pairwise (fun a b=>a≤b) := by
    have he := List.pairwise_mergeSort (le:=fun a b : Nat=>decide (a≤b))
      (by simp only [decide_eq_true_eq];intros;omega)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq];intros;omega) e
    simpa only [decide_eq_true_eq] using he
  have h₂ : ManyAhead p s u (10^10) := by
    intro i hi
    exact Or.inr (List.mem_mergeSort.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  have h₃ : ManyAhead 1 s u (10^10) := by
    intro i hi
    rw [Nat.one_mul]
    exact Or.inr (List.mem_mergeSort.mpr (List.mem_append_left _ hi))
  have h₄ : ∀ y∈u, 10^10≤y ∧ y≤A := by
    intro y hy
    rcases List.mem_append.mp (List.mem_mergeSort.mp hy) with h₅|h₅
    · have := h.bound _ h₅
      omega
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h₅
    have := h.bound _ hi
    omega
  obtain ⟨i,j,hij,hj⟩ := h.walk hn hh hd hb (h.begin_plan _ ha) h₂ h₃ h₁ h₄
  have hl := h.length
  simp only [u,e,List.length_mergeSort,List.length_append,List.length_map] at hj
  exact ⟨i,j,hij,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.ManyAhead.finish
#print axioms A211384Rounding.ManyAhead.next
#print axioms A211384Rounding.ManyShort.walk
#print axioms A211384Rounding.ManyShort.end_plan
