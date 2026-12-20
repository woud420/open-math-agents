import A211384Track22FiniteTieParentOrder

/-!
# Uniform four thirds contraction at both even and odd indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_parent_even (hf : ∀ r∈l, (f r)^3*r^4≤y^3) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, r=2 ∨ tieStart r) :
    1000*(l.map f).sum≤987*y := by
  apply tie_list_take (b:=397) (c:=590) (r:=2) hf ho (by decide)
  intro l₁ hl₁ h₁
  have hf₁ := fun r hr=>hf r (hl₁ r hr).1
  apply tie_list_take (b:=232) (c:=358) (r:=3) hf₁ h₁ (by decide)
  intro l₂ hl₂ h₂
  have hf₂ := fun r hr=>hf₁ r (hl₂ r hr).1
  apply tie_list_take (b:=117) (c:=241) (r:=5) hf₂ h₂ (by decide)
  intro l₃ hl₃ h₃
  have hf₃ := fun r hr=>hf₂ r (hl₃ r hr).1
  apply tie_list_take (b:=33) (c:=208) (r:=13) hf₃ h₃ (by decide)
  intro l₄ hl₄ h₄
  have hf₄ := fun r hr=>hf₃ r (hl₄ r hr).1
  apply tie_list_take (b:=20) (c:=188) (r:=19) hf₄ h₄ (by decide)
  intro l₅ hl₅ h₅
  apply tie_cube_tail_price (r:=19) _ (by decide)
  refine tie_cube_tail (fun r hr=>hf₄ r (hl₅ r hr).1) h₅ ?_
  intro r hr
  obtain ⟨hr,hv₅⟩ := hl₅ r hr
  obtain ⟨hr,hv₄⟩ := hl₄ r hr
  obtain ⟨hr,hv₃⟩ := hl₃ r hr
  obtain ⟨hr,hv₂⟩ := hl₂ r hr
  obtain ⟨hr,hv₁⟩ := hl₁ r hr
  have hh := hl r hr
  unfold tieStart at hh
  omega

theorem tie_parent_sum (hf : ∀ r∈tieCostList z, (f r)^3*r^4≤y^3) :
    1000*((tieCostList z).map f).sum≤987*y := by
  by_cases he : 2∣z
  · exact tie_parent_even hf (tie_parent_order z) (fun _ hr=>tie_parent_start he hr)
  exact Nat.le_trans (tie_cube_odd hf (tie_parent_order z) (fun _ hr=>tie_parent_prime he hr))
    (Nat.mul_le_mul_right _ (by decide))

end A211384Rounding
#print axioms A211384Rounding.tie_parent_even
#print axioms A211384Rounding.tie_parent_sum
