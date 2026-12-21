import A211384Track22FiniteOrbitPaid

/-!
# The binary reset is exactly the lcm over the odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_delete_product (hz : 1<z) (hm : a z=modulus z)
    (ha : a (2*z)=modulus (2*z)) :
    a (2*z)∣∏ r∈z.primeFactors,originAssign z.primeFactors (orbitDelete z) r := by
  have hp : ∀ r∈z.primeFactors, 0<orbitDelete z r := fun _ hr=>
    positive (Nat.mul_pos (by decide) (joint_hept_pos hr))
  rw [origin_assign_all hp]
  have h₁ : ∀ r, IsPrime r → ∀ x,z=r*x → a (2*x)∣z.primeFactors.lcm (orbitDelete z) := by
    intro r hr x he
    have hv : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨x,he⟩,by omega⟩
    have hh : orbitDelete z r=a (2*x) := by
      unfold orbitDelete
      rw [he,Nat.mul_div_cancel_left _ (by have := hr.large;omega)]
    rw [←hh]
    exact Finset.dvd_lcm hv
  have h₂ : a z∣z.primeFactors.lcm (orbitDelete z) := by
    rw [hm]
    by_contra hh
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hh
    exact hv (dvd_trans (divides (Nat.dvd_mul_left ..)) (h₁ r hr i he))
  rw [ha]
  by_contra hh
  obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hh
  by_cases h₃ : r=2
  · subst r
    exact hv (by rwa [←Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he])
  have h₄ : r∣z := ((prime_iff.mp hr).dvd_mul.mp (show r∣2*z from ⟨i,he⟩)).resolve_left
    (fun hd=>h₃ ((Nat.prime_dvd_prime_iff_eq (prime_iff.mp hr) Nat.prime_two).mp hd))
  obtain ⟨x,hx⟩ := h₄
  rw [hx,Nat.mul_left_comm] at he
  have := Nat.eq_of_mul_eq_mul_left (by have := hr.large;omega : 0<r) he
  exact hv (by rw [←this];exact h₁ r hr x hx)

end A211384Rounding
#print axioms A211384Rounding.orbit_delete_product
