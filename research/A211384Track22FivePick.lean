import A211384Track22FiveExpand

/-!
# A separated list with either one or four additional quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E : Nat}

def nineList (p A B C D E : Nat) := [A,B,C,D,E,B/p,C/p,D/p,E/p]

theorem four_picks (hl : (nineList p A B C D E).Nodup) :
    [pickAt p B,pickAt p C,pickAt p D,pickAt p E].Nodup := by
  have hh (i j : Nat) (h₁ : i≠j) (h₂ : i≠j/p) (h₃ : j≠i/p) (h₄ : i/p≠j/p) :
      pickAt p i≠pickAt p j := by
    rcases pick_mem p i with ha|ha <;> rcases pick_mem p j with hb|hb <;>
      rw [ha,hb] <;> first | assumption | exact Ne.symm h₃
  simp [nineList] at hl ⊢
  obtain ⟨_,⟨h₁,h₂,h₃,_,h₄,h₅,h₆⟩,⟨h₇,h₈,h₉,_,h₁₀,h₁₁⟩,⟨h₁₂,h₁₃,h₁₄,_,h₁₅⟩,
    ⟨h₁₆,h₁₇,h₁₈,_⟩,⟨h₁₉,h₂₀,h₂₁⟩,⟨h₂₂,h₂₃⟩,h₂₄⟩ := hl
  exact ⟨⟨hh B C h₁ h₄ h₉ h₁₉,hh B D h₂ h₅ h₁₃ h₂₀,hh B E h₃ h₆ h₁₆ h₂₁⟩,
    ⟨hh C D h₇ h₁₀ h₁₄ h₂₂,hh C E h₈ h₁₁ h₁₇ h₂₃⟩,hh D E h₁₂ h₁₅ h₁₈ h₂₄⟩

theorem FiveRules.choose_four (h : FiveRules n b y t) (hp : p%3=2)
    (hl : (nineList p A B C D E).Nodup)
    (ha : ∀ i∈nineList p A B C D E, Anchor y i ∧ i≤A)
    (hd : ∀ i∈[B,C,D,E], p∣i) :
    ∃ w x v z, FiveSpaced [A,B,C,D,E,B/p,C/p,D/p,E/p,w,x,v,z] ∧
      B/p≤4*w ∧ C/p≤4*x ∧ D/p≤4*v ∧ E/p≤4*z ∧
      (∀ i∈[w,x,v,z],1<i ∧ i≤A ∧ Q 2 i≤b) := by
  have hh (i) (hi : i∈[B,C,D,E]) : i∈nineList p A B C D E ∧ i/p∈nineList p A B C D E := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [nineList]
  have he (i) (hi : i∈[B,C,D,E]) :
      pickAt p i∈nineList p A B C D E ∧ (pickAt p i)%3=1 := by
    obtain ⟨hi',hj⟩ := hh i hi
    refine ⟨?_,h.pick hp (ha i hi').1 (hd i hi)⟩
    rcases pick_mem p i with he|he <;> rw [he] <;> assumption
  have hf (i) (hi : i∈[B,C,D,E]) := h.pick_bound hp (ha i (hh i hi).1).1
    (ha _ (hh i hi).2).1 (hd i hi) (ha i (hh i hi).1).2
  have hg := h.expand hl (four_picks hl) (fun i hi => (ha i hi).1) (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact he B (by simp)
    · exact he C (by simp)
    · exact he D (by simp)
    exact he E (by simp))
  have h₁ := hf B (by simp)
  have h₂ := hf C (by simp)
  have h₃ := hf D (by simp)
  have h₄ := hf E (by simp)
  refine ⟨_,_,_,_,hg,h₁.1,h₂.1,h₃.1,h₄.1,?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨h₁.2,h₂.2,h₃.2,h₄.2,by simp⟩

end A211384Rounding
#print axioms A211384Rounding.four_picks
#print axioms A211384Rounding.FiveRules.choose_four
