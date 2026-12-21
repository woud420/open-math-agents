import A211384Track22FiniteJointLossOrbitFull47

/-!
# A fourth shift above twenty-nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_pair29 (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 5∈z.primeFactors) (hr : 7∈z.primeFactors) (hs : 17∈z.primeFactors)
    (hv : 29∈z.primeFactors) (hw : w∈z.primeFactors) (hi : 31≤w) :
    jointHept z 5*jointHept z 7*jointHept z 17*jointHept z 29*jointHept z w≤a (z-1)^5 := by
  by_cases he : w=47
  · exact h.joint_hept_47 hc hn hp hr hs hv hw rfl rfl rfl rfl he
  have h₀ : w≤43 ∨ 50≤w := by
    have ht : w≠45 := by intro ha;have := (Nat.mem_primeFactors.mp hw).1;rw [ha] at this;exact (by decide : ¬Nat.Prime 45) this
    have hu : w≠49 := by intro ha;have := (Nat.mem_primeFactors.mp hw).1;rw [ha] at this;exact (by decide : ¬Nat.Prime 49) this
    have := odd_prime_not_even (joint_orbit_factor hw).prime (by omega)
    omega
  let k := 2*((w+14)/29)+1
  have h₁ : 0<k ∧ ¬2∣k ∧ 2*w≤k*29 ∧ 10*k≤w := by
    unfold k
    by_cases hl : 70≤w
    · omega
    omega
  have h₂ := h.joint_full_shift_split hc hn hp hv hw (.inr (by decide)) hi h₁.2.2.1
    h₁.1 h₁.2.1 h₁.2.2.2
  have h₃ := h.joint_full_side hc hn hp hr
  have h₄ := h.joint_hept_single hc hn hs (by decide)
  exact le_trans (le_of_eq (by simp only [jointHept];ring))
    (le_trans (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₃ h₄)) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_pair29
