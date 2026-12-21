import A211384Track22FiniteOrbitTrimPattern

/-!
# Bounding the product of the two primes in a sparse cover
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_pattern_pair (ho : OrbitTrimPattern q z 2) (_hq : 0<q) :
    ∃ r∈z.primeFactors,∃ s∈z.primeFactors,r<s ∧ s<q ∧ r*s<27*q := by
  obtain ⟨S,hS,hc,⟨r,hr,s,hs,hl,hm⟩,he⟩ := ho
  have h₁ : ({r,s} : Finset Nat)⊆S := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have h₂ := Finset.eq_of_subset_of_card_le h₁ (by rw [Finset.card_pair hl.ne];exact hc)
  rw [←h₂,Finset.prod_pair hl.ne] at he
  have hr' := (Finset.mem_erase.mp (hS hr)).2
  have hs' := (Finset.mem_erase.mp (hS hs)).2
  have hr₀ := (Nat.mem_primeFactors.mp hr').1.pos
  have hs₀ := (Nat.mem_primeFactors.mp hs').1.pos
  refine ⟨r,hr',s,hs',hl,hm,?_⟩
  have h₃ (u : Nat) (hu : u<q) : (2*(q/u)+1)*u≤3*q := by
    rw [Nat.succ_mul,Nat.mul_assoc]
    have := Nat.div_mul_le_self q u
    omega
  have h₄ := Nat.mul_lt_mul_of_pos_right he (Nat.mul_pos hr₀ hs₀)
  rw [Nat.mul_assoc 3,Nat.mul_mul_mul_comm (2*(q/r)+1)] at h₄
  have h₅ := lt_of_lt_of_le h₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (h₃ r (by omega))
    (h₃ s hm)))
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  exact lt_of_lt_of_eq h₅ (by ring)

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_pattern_pair
