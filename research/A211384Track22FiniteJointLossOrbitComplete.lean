import A211384Track22FiniteJointLossOrbitCloseSeven

/-!
# Seven prime factors with no two, three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_hept_complete (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (he : ∀ r∈z.primeFactors,7≤r) (hl : z.primeFactors.card=7) :
    (∏ r∈z.primeFactors,jointHept z r)≤a (z-1)^7 := by
  let e := z.primeFactors
  let f := e.orderEmbOfFin hl
  have hf : ∀ i : Fin 7, f i∈z.primeFactors := fun i=>e.orderEmbOfFin_mem hl i
  by_cases h₀ : 11≤f 0
  · refine h.joint_hept_seven hc hn ?_ hl
    intro r hr
    have hx : Finset.univ.image f=e := Finset.image_orderEmbOfFin_univ e hl
    change r∈e at hr
    rw [←hx] at hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact le_trans h₀ (f.monotone (Fin.zero_le _))
  have hw := he _ (hf 0)
  have hp := joint_orbit_primes (joint_orbit_factor (hf 0)).prime (by omega)
  have heq : f 0=7 := by omega
  have ho : JointHeptLine z (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) :=
    ⟨heq ▸ hf 0, hf 1,hf 2,hf 3,hf 4,hf 5,hf 6,
      lt_of_eq_of_lt heq.symm (f.strictMono (by decide)),f.strictMono (by decide),
      f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),
      f.strictMono (by decide)⟩
  have hh : Finset.univ.image f=e := Finset.image_orderEmbOfFin_univ e hl
  change (∏ i∈e,jointHept z i)≤_
  rw [←hh,Finset.prod_image f.injective.injOn]
  have hx : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  rw [hx]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  rw [heq]
  by_cases hw' : f 6≤31
  · exact le_trans (le_of_eq (by ac_rfl)) (h.joint_hept_close hc hn ho hw')
  have := joint_orbit_primes (joint_orbit_factor (hf 6)).prime (by omega)
  exact le_trans (le_of_eq (by ac_rfl)) (h.joint_hept_far hc hn ho (by omega))

theorem Peak.joint_hept_complete (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (he : ∀ r∈z.primeFactors,7≤r) (hl : z.primeFactors.card=7) :
    a (Nat.sqrt z)*Q 2 z^3<a (z-1)^5 := by
  have hc : ¬Nat.Prime z := by
    intro hp
    rw [Nat.Prime.primeFactors hp,Finset.card_singleton] at hl
    omega
  have hq := h.pair.right.large
  exact h.joint_hept_final hz hs hf hh hl
    (h.before.joint_hept_complete hc (Nat.le_mul_of_pos_left _ (by omega)) he hl)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_complete
#print axioms A211384Rounding.Peak.joint_hept_complete
