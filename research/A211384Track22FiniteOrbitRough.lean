import A211384Track22FiniteOrbitLCM

/-!
# Seven prime factors cannot all be large after an odd-side drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_rough (h : Prior n) (hn : z≤n) (hz : 1<z)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z))
    (hl : z.primeFactors.card=7) (he : ∀ r∈z.primeFactors,2^18≤r) :
    a (2*z)^3≤a (z-1)^11 := by
  let f := orbitDelete z
  have hp : ∀ r∈z.primeFactors, 0<f r := fun _ hr=>
    positive (Nat.mul_pos (by decide) (joint_hept_pos hr))
  have h₁ := orbit_delete_product hz hm ha
  have h₂ := Finset.prod_pos (s:=z.primeFactors)
    (fun r hr=>origin_assign_pos (hp r hr) z.primeFactors)
  refine le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd h₂ h₁) 3) (orbit_pair_average hl ?_)
  intro r hr s hs hne
  have h₃ : ({r,s}:Finset Nat)⊆z.primeFactors := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hr
    exact hs
  have h₄ := origin_assign_subset h₃ hp
  rw [Finset.prod_pair hne,Finset.lcm_insert,Finset.lcm_singleton] at h₄
  rw [normalize_eq] at h₄
  have h₅ := Nat.le_of_dvd (Nat.lcm_pos (hp r hr) (hp s hs)) h₄
  exact le_trans (Nat.pow_le_pow_left h₅ _) (h.orbit_pair_paid hr hs hne
    (he r hr) (he s hs) hn)

theorem Peak.orbit_rough_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hl : z.primeFactors.card=7) (he : ∀ r∈z.primeFactors,2^18≤r)
    (hu : 6^81≤z) (hq : 2^40≤q) (hm : 0<m) (hp : spanGridFactor m*z≤q^m) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨h₁,h₂,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₃ := h.before.orbit_rough (Nat.le_mul_of_pos_left _ (by omega)) h.base h₁ h₂ hl he
  exact not_lt_of_ge h₃ (h.orbit_exponent_power hz hs hf hh hu hq hm hp)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_rough
#print axioms A211384Rounding.Peak.orbit_rough_descent
