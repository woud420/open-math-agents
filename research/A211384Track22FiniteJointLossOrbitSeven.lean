import A211384Track22FiniteJointLossOrbitSupply

/-!
# Three copies for seven factors with least prime at least eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_hept_adj (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 11≤r) (hk : 31≤s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  by_cases hj : 15≤r
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul (h.joint_hept_single hc hn hr hj)
      (h.joint_hept_single hc hn hs (by omega))
  have ho := odd_prime_not_even (joint_orbit_factor hr).prime (by omega)
  exact h.joint_hept_supply hc hn hr hs hi (by omega) hk

theorem Prior.joint_hept_next (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 13≤r) (hk : 29≤s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  by_cases hj : 15≤r
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul (h.joint_hept_single hc hn hr hj)
      (h.joint_hept_single hc hn hs (by omega))
  have ho := odd_prime_not_even (joint_orbit_factor hr).prime (by omega)
  exact h.joint_hept_supplement hc hn hr hs (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem Prior.joint_hept_seven (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (he : JointHept z) (hl : z.primeFactors.card=7) :
    (∏ r∈z.primeFactors, jointHept z r)≤a (z-1)^7 := by
  let e := z.primeFactors
  let f := e.orderEmbOfFin hl
  have hf : ∀ i : Fin 7, f i∈z.primeFactors := fun i=>e.orderEmbOfFin_mem hl i
  have hm : ∀ i : Fin 7, f i=11 ∨ f i=13 ∨ f i=17 ∨ f i=19 ∨
      f i=23 ∨ f i=29 ∨ f i=31 ∨ 37≤f i := by
    intro i
    have hi := he _ (hf i)
    have := joint_orbit_primes (joint_orbit_factor (hf i)).prime (by omega)
    omega
  have h₀ : 11≤f 0 := he _ (hf _)
  have h₁ : 13≤f 1 := by
    have := f.strictMono (show (0:Fin 7)<1 by decide)
    have := hm 1
    omega
  have h₂ : 17≤f 2 := by
    have := f.strictMono (show (1:Fin 7)<2 by decide)
    have := hm 2
    omega
  have h₃ : 19≤f 3 := by
    have := f.strictMono (show (2:Fin 7)<3 by decide)
    have := hm 3
    omega
  have h₄ : 23≤f 4 := by
    have := f.strictMono (show (3:Fin 7)<4 by decide)
    have := hm 4
    omega
  have h₅ : 29≤f 5 := by
    have := f.strictMono (show (4:Fin 7)<5 by decide)
    have := hm 5
    omega
  have h₆ : 31≤f 6 := by
    have := f.strictMono (show (5:Fin 7)<6 by decide)
    have := hm 6
    omega
  have h₇ := h.joint_hept_adj hc hn (hf 0) (hf 6) h₀ h₆
  have h₈ := h.joint_hept_next hc hn (hf 1) (hf 5) h₁ h₅
  have h₉ := h.joint_hept_single hc hn (hf 2) (by omega)
  have h₁₀ := h.joint_hept_single hc hn (hf 3) (by omega)
  have h₁₁ := h.joint_hept_single hc hn (hf 4) (by omega)
  have hh : Finset.univ.image f=e := Finset.image_orderEmbOfFin_univ e hl
  change (∏ i∈e,jointHept z i)≤_
  rw [←hh,Finset.prod_image f.injective.injOn]
  have hx : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  rw [hx]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul h₇ h₈)
      (Nat.mul_le_mul h₉ (Nat.mul_le_mul h₁₀ h₁₁))) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_adj
#print axioms A211384Rounding.Prior.joint_hept_next
#print axioms A211384Rounding.Prior.joint_hept_seven
