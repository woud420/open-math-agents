import A211384Track22FiniteGreedyOriginWideTriangleResult

/-!
# Unconditional overlap when the repeated prime lies between twenty-three and thirty-one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginSept.triangle_three (o : OriginSept z q r s t u v w)
    (hp : p≤31) (hq : 11≤q) (hl : 23≤p) (hs : p≤s) :
    2*(∏ i∈originBelow p z,(p/i+1))+5≤p := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have h₇ : originBelow p z⊆({q,r} : Finset Nat) := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    simp only [o.hset,Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    omega
  have h₈ := Finset.prod_le_prod_of_subset_of_one_le' (f:=fun i=>p/i+1)
    h₇ (fun _ _ _=>Nat.succ_pos _)
  rw [Finset.prod_pair h₁.ne] at h₈
  have h₉ : p/q<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by omega)
  have h₁₀ : p/r<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<r)).mpr (by omega)
  have := Nat.mul_le_mul (show p/q+1≤3 by omega) (show p/r+1≤3 by omega)
  omega

theorem origin_triangle_small (hp : p=23 ∨ p=29 ∨ p=31)
    (hr : 13≤r) (hs : 17≤s) :
    OriginTriangleFit p r s ∨ p=29 ∧ r<17 := by
  rcases hp with rfl|rfl|rfl
  · exact Or.inl ⟨2,3,3,by decide,by decide,by decide,.inr (by decide),
      .inr (by decide),by decide,by omega,by omega,by have := Nat.mul_le_mul hr hs;omega⟩
  · by_cases ht : 17≤r
    · exact Or.inl ⟨2,3,3,by decide,by decide,by decide,.inr (by decide),
        .inr (by decide),by decide,by omega,by omega,by have := Nat.mul_le_mul ht hs;omega⟩
    exact Or.inr ⟨rfl,by omega⟩
  exact Or.inl ⟨3,2,5,by decide,by decide,by decide,.inl (by decide),
    .inr (by decide),by decide,by omega,by omega,by have := Nat.mul_le_mul hr hs;omega⟩

end A211384Rounding
#print axioms A211384Rounding.OriginSept.triangle_three
#print axioms A211384Rounding.origin_triangle_small
