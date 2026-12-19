import A211384Track22InterpFarFit

/-!
# A multiple of the cofactor between the two square estimates
-/
namespace A211384Rounding

variable {r s i q : Nat}

theorem interp_far_room (hr : IsPrime r) (hs : IsPrime s) (hg : 3≤r)
    (hl : 2*r<s) (hi : 4≤i) (hu : r*i<2*s) (hv : 2*s<r*i+r)
    (he : ¬(r=3 ∧ (s=7 ∨ s=13)) ∧ ¬(r=5 ∧ (s=11 ∨ s=17)) ∧ ¬(r=7 ∧ s=17)) :
    4*r-2+15*s≤5*((2*r-1)*i) ∨
      i=4 ∧ 11*s≤14*(2*r-1) ∧ 13≤r := by
  have hx := odd_prime_not_even hr hg
  have hy := odd_prime_not_even hs (by omega)
  have h₃ : r≠9 := fun h=>by subst r;have := hr.factors 3 ⟨3,rfl⟩;omega
  have h₄ : r≠15 := fun h=>by subst r;have := hr.factors 3 ⟨5,rfl⟩;omega
  have h₅ : s≠9 := fun h=>by subst s;have := hs.factors 3 ⟨3,rfl⟩;omega
  have h₆ : s≠15 := fun h=>by subst s;have := hs.factors 3 ⟨5,rfl⟩;omega
  have h₇ : s≠21 := fun h=>by subst s;have := hs.factors 3 ⟨7,rfl⟩;omega
  have h₈ : s≠25 := fun h=>by subst s;have := hs.factors 5 ⟨5,rfl⟩;omega
  have h₉ : s≠27 := fun h=>by subst s;have := hs.factors 3 ⟨9,rfl⟩;omega
  by_cases hm : 17≤r
  · by_cases ht : i=4
    · subst i
      rw [Nat.mul_comm r 4] at hv
      omega
    have hz := Nat.mul_le_mul_right (i-5) (show 15≤r by omega)
    rw [Nat.mul_sub r,Nat.mul_comm r 5] at hz
    have hz' := Nat.mul_le_mul_left r (show 5≤i by omega)
    rw [Nat.mul_comm r 5] at hz'
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  rcases show r=3 ∨ r=5 ∨ r=7 ∨ r=11 ∨ r=13 by omega with h|h|h|h|h <;> subst r <;> omega

theorem interp_far_make (hr : 3≤r) (hi : 4≤i)
    (hq : 3≤q) (ho : ¬2∣q) (hn : q≠9)
    (hd : 4*r-2+15*s≤5*((2*r-1)*i) ∨ i=4 ∧ 11*s≤14*(2*r-1) ∧ 13≤r)
    (he : q=5 → i=4 → 13≤r → False) :
    ∃ j, 0<j ∧ s*q≤(2*r-1)*j ∧ 3*j≤i*q := by
  let j := i*q/3
  have ht := Nat.mul_le_mul_right q hi
  have hj : 3*j≤i*q ∧ i*q≤3*j+2 := by unfold j;omega
  refine ⟨j,by omega,?_,hj.1⟩
  rcases hd with h|⟨h,h₁,h₂⟩
  · by_cases h₀ : q=3
    · subst q
      rw [show j=i by unfold j;omega,Nat.mul_comm s 3]
      omega
    have h₁ := Nat.mul_le_mul_right q h
    rw [Nat.add_mul,Nat.mul_assoc 15,Nat.mul_assoc 5,Nat.mul_assoc (2*r-1)] at h₁
    have h₂ := Nat.mul_le_mul_left (4*r-2) (show 5≤q by omega)
    rw [Nat.mul_comm _ 5] at h₂
    have h₃ := Nat.mul_le_mul_left (2*r-1) hj.2
    rw [Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_comm _ 2] at h₃
    omega
  subst i
  have h₀ : q≠5 := fun hh=>he hh rfl h₂
  have h₃ : 14*q≤11*j := by unfold j;omega
  have h₄ := Nat.mul_le_mul_right q h₁
  have h₅ := Nat.mul_le_mul_left (2*r-1) h₃
  rw [Nat.mul_assoc,Nat.mul_assoc 14] at h₄
  rw [Nat.mul_left_comm _ 14,Nat.mul_left_comm _ 11] at h₅
  omega

end A211384Rounding
#print axioms A211384Rounding.interp_far_room
#print axioms A211384Rounding.interp_far_make
