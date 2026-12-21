import A211384Track22FiniteOrbitTrimOne

/-!
# Removing all deletions at least as large as the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

theorem orbit_trim_cancel (hq : 0<q) (hz : 0<z) (ht : S⊆z.primeFactors)
    (he : ∀ r∈S,r≠s → q≤r) (hs : s∈S)
    (hd : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r))) (hb : 0<t) :
    ∃ d,0<d ∧ d≤t*a (z-1)^(S.card-1) ∧ Q q z∣d*cofaceFree q z (z/s) := by
  let f := fun r=>cofaceFree q z (z/r)
  have h₁ := Finset.prod_pos (fun r (hr : r∈S.erase s)=>
    coface_free_pos (z:=z) hq (tie_mass_div (ht (Finset.mem_erase.mp hr).2)).1)
  refine ⟨t*(∏ r∈S.erase s,f r),Nat.mul_pos hb h₁,?_,?_⟩
  · rw [←Finset.card_erase_of_mem hs,←Finset.prod_const]
    apply Nat.mul_le_mul_left
    exact Finset.prod_le_prod' fun r hr=>orbit_trim_single hq hz
      (ht (Finset.mem_erase.mp hr).2) (he r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1)
  rw [Nat.mul_assoc,Finset.prod_erase_mul _ _ hs]
  exact hd

theorem orbit_trim_gcd_pos (hq : 0<q) (ht : S⊆z.primeFactors) :
    0<orbitTrimGcd q z S :=
  Finset.prod_pos fun _ hr=>Nat.gcd_pos_of_pos_left _
    (positive (Nat.mul_pos hq (tie_mass_div (ht hr)).1))

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_cancel
#print axioms A211384Rounding.orbit_trim_gcd_pos
