import A211384Track22FiniteJointLossTwinDescent

/-!
# Shifting a binary pair to a fixed fraction of the whole interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointBinaryPlaces (r s : Nat) :=
  ∃ i j,0< i ∧ 0<j ∧ ¬2∣i ∧ ¬2∣j ∧ 2*i<r ∧ 2*j*r≤ i*s ∧ s≤29*j

theorem joint_places_large (hr : 3≤r) (ho : ¬2∣r) (hs : 11≤s) :
    JointBinaryPlaces r s := by
  let i := 2*((r-3)/4)+1
  let j := 2*((s-10)/20)+1
  have hi : 0< i ∧ ¬2∣i ∧ 2*i<r ∧ r≤5*i := by unfold i;omega
  have hj : 0<j ∧ ¬2∣j ∧ 10*j≤s ∧ s≤29*j := by unfold j;omega
  refine ⟨i,j,hi.1,hj.1,hi.2.1,hj.2.1,hi.2.2.1,?_,hj.2.2.2⟩
  exact le_trans (Nat.mul_le_mul_left _ hi.2.2.2) (le_trans
    (le_of_eq (show 2*j*(5*i)=i*(10*j) by ring)) (Nat.mul_le_mul_left _ hj.2.2.1))

theorem joint_places_two (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hp : 2<r) (hi : r<s) (hn : ¬(r=3 ∧ s=5)) :
    JointBinaryPlaces r s ∨ JointBinaryPlaces s r := by
  by_cases hh : 11≤s
  · exact Or.inl (joint_places_large hp (odd_prime_not_even (prime_iff.mpr hr) hp) hh)
  have := odd_prime_not_even (prime_iff.mpr hr) hp
  have := odd_prime_not_even (prime_iff.mpr hs) (by omega)
  have : s≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hs
  have h₁ : s=7 := by omega
  by_cases h₂ : r=3
  · exact Or.inl ⟨1,1,by decide,by decide,by decide,by decide,by omega,by omega,by omega⟩
  exact Or.inr ⟨3,1,by decide,by decide,by decide,by decide,by omega,by omega,by omega⟩

theorem joint_place_composite (hc : ¬Nat.Prime z)
    (hr : r∈z.primeFactors) : 1<z/r ∧ r*(z/r)=z := by
  obtain ⟨hm,he,_⟩ := Nat.mem_primeFactors.mp hr
  have hv := Nat.mul_div_cancel' he
  have hx := (tie_mass_div hr).1
  refine ⟨?_,hv⟩
  by_contra! ha
  rw [show z/r=1 by omega,Nat.mul_one] at hv
  exact hc (hv ▸ hm)

end A211384Rounding
#print axioms A211384Rounding.joint_places_large
#print axioms A211384Rounding.joint_places_two
#print axioms A211384Rounding.joint_place_composite
