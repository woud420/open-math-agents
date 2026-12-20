import A211384Track22FiniteTieCubeRest

/-!
# A four thirds estimate for odd cofactors without proper multiples of three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_cube_odd (hf : ∀ r∈l, (f r)^3*r^4≤y^3) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, 3≤r ∧ ¬2∣r ∧ (3∣r → r=3)) :
    1000*(l.map f).sum≤936*y := by
  apply tie_list_take (b:=232) (c:=704) (r:=3) hf ho (by decide)
  intro l₁ hl₁ h₁
  have hf₁ := fun r hr=>hf r (hl₁ r hr).1
  apply tie_list_take (b:=117) (c:=587) (r:=5) hf₁ h₁ (by decide)
  intro l₂ hl₂ h₂
  have hf₂ := fun r hr=>hf₁ r (hl₂ r hr).1
  apply tie_list_take (b:=75) (c:=512) (r:=7) hf₂ h₂ (by decide)
  intro l₃ hl₃ h₃
  have hf₃ := fun r hr=>hf₂ r (hl₃ r hr).1
  apply tie_list_take (b:=41) (c:=471) (r:=11) hf₃ h₃ (by decide)
  intro l₄ hl₄ h₄
  have hf₄ := fun r hr=>hf₃ r (hl₄ r hr).1
  apply tie_list_take (b:=33) (c:=438) (r:=13) hf₄ h₄ (by decide)
  intro l₅ hl₅ h₅
  refine tie_cube_rest (fun r hr=>hf₄ r (hl₅ r hr).1) h₅ ?_
  intro r hr
  obtain ⟨hr,hv₅⟩ := hl₅ r hr
  obtain ⟨hr,hv₄⟩ := hl₄ r hr
  obtain ⟨hr,hv₃⟩ := hl₃ r hr
  obtain ⟨hr,hv₂⟩ := hl₂ r hr
  obtain ⟨hr,hv₁⟩ := hl₁ r hr
  obtain ⟨he,hh,ht⟩ := hl r hr
  exact ⟨by omega,hh,fun h=>hv₁ (ht h)⟩

end A211384Rounding
#print axioms A211384Rounding.tie_cube_odd
