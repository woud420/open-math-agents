import A211384Track22FourBoundRanges

/-!
# A sevenfold square bound at every ratio above fourteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_plan (hx : 1000≤x) (hy : 14*x≤y) : FbPlan x y := by
  by_cases h3_9 : 10*y≤178*x
  · exact fb_3_9 hx (by omega) h3_9
  by_cases h5_11 : 10*y≤218*x
  · exact fb_5_11 hx (by omega) h5_11
  by_cases h5_13 : 10*y≤258*x
  · exact fb_5_13 hx (by omega) h5_13
  by_cases h5_15 : 10*y≤298*x
  · exact fb_5_15 hx (by omega) h5_15
  by_cases h7_19 : 10*y≤378*x
  · exact fb_7_19 hx (by omega) h7_19
  by_cases h9_25 : 10*y≤492*x
  · exact fb_9_25 hx (by omega) h9_25
  by_cases h13_31 : 10*y≤550*x
  · exact fb_13_31 hx (by omega) h13_31
  obtain ⟨d,i,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fb_room hx (by omega : 50*x≤y)
  have h₇ : FbFit x (3*(i*d)) := ⟨d,3*i,h₁,h₂,by omega,by omega,by rw [Nat.mul_assoc]⟩
  exact ⟨i*d,3*(i*d),12,⟨d,i,h₁,h₂,h₃,h₄,rfl⟩,h₇,h₅,by omega,h₅,by omega,by omega⟩

theorem Prior.fb_square (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hn : 14*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 (7*y)≤b) :
    Q 7 x^2≤b^4*Q 7 y := by
  obtain ⟨u,v,m,hu,hv,h₁,h₂,h₃,h₄,h₅⟩ := fb_plan hx hy
  exact h.fb_overlap (by omega) hu hv h₁ h₂ h₃ h₄ h₅ hn hc hf hg

end A211384Rounding
#print axioms A211384Rounding.fb_plan
#print axioms A211384Rounding.Prior.fb_square
