import A211384Track22CofaceThirdsPower

/-!
# Using a doubled base when the deleted prime is odd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem pair_twice (hp : IsPrime p) (hr : IsPrime r) (ho : 3≤r) (hne : p≠r) :
    ∃ u v, 0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧ p≤u*2 ∧ r≤v*2 ∧ u*(v*2)<p*r := by
  have hp' := hp.large
  by_cases he : p=2
  · refine ⟨1,(r+1)/2,by decide,by omega,.inl (by decide),by omega,by omega,?_⟩
    subst p
    omega
  have hw : p≠4 ∧ r≠4 := by
    constructor
    · rintro rfl
      have := hp.factors 2 (by decide)
      omega
    · rintro rfl
      have := hr.factors 2 (by decide)
      omega
  by_cases h₃ : r=3
  · subst r
    refine ⟨2*((p+1)/4)+1,2,by omega,by decide,.inl (by omega),?_,by decide,?_⟩
    · omega
    omega
  let u := (p+1)/2
  let v := 2*((r+1)/4)+1
  have hu : 3*u≤2*p := by unfold u;omega
  have hv : 4*v<3*r := by unfold v;omega
  have hl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hu)
    (Nat.mul_lt_mul_of_pos_left hv (by omega : 0<2*p))
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2] at hl
  exact ⟨u,v,by omega,by omega,.inr (by unfold v;omega),by unfold u;omega,
    by unfold v;omega,by rw [←Nat.mul_assoc];omega⟩

end A211384Rounding
#print axioms A211384Rounding.pair_twice
