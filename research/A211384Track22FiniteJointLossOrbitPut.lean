import A211384Track22FiniteJointLossOrbitSave

/-!
# A square-root factor survives the three-copy comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_hept_lower (hl : z.primeFactors.card=7) (hm : a z=modulus z) :
    a z*a (Nat.sqrt z)≤∏ i∈z.primeFactors,a (z/i) := by
  let f := z.primeFactors.orderEmbOfFin hl
  have hf : ∀ i : Fin 7, Factor z (f i) :=
    fun i=>joint_orbit_factor (z.primeFactors.orderEmbOfFin_mem hl i)
  have hg : ∀ i : Fin 7, f i∈z.primeFactors := fun i=>z.primeFactors.orderEmbOfFin_mem hl i
  have h₁ := f.strictMono (show (0:Fin 7)<1 by decide)
  have h₂ := f.strictMono (show (1:Fin 7)<2 by decide)
  have h₃ := f.strictMono (show (2:Fin 7)<3 by decide)
  have h₄ := f.strictMono (show (3:Fin 7)<4 by decide)
  obtain ⟨x,hx⟩ := (hf 0).corner_five (hf 1) (hf 2) (hf 3) (hf 4) h₁ h₂ h₃ h₄
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (hg 0)).2.2
  have h₅ := Nat.pos_of_mul_pos_left (hx ▸ hz : 0<_*x)
  let d := (f 2)*(f 3)*(f 4)*x
  have h₆ : z=(f 0*f 1)*d := by rw [hx];unfold d;ac_rfl
  have h₇ := (hf 4).prime.large
  have h₈ : f 0*f 1≤d := by
    unfold d
    exact le_trans (Nat.mul_le_mul (le_trans h₁.le h₂.le) (le_trans h₂.le h₃.le))
      (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ h₅))
  have h₉ := Nat.sqrt_le_sqrt (le_trans h₆.le (Nat.mul_le_mul_right d h₈))
  rw [Nat.sqrt_eq] at h₉
  apply le_trans _ (joint_hept_save (hg 0) (hg 1) h₁.ne ⟨d,h₆⟩ hm)
  have h₁₀ := Nat.mul_pos (Nat.zero_lt_of_lt (hf 0).prime.large)
    (Nat.zero_lt_of_lt (hf 1).prime.large)
  apply Nat.mul_le_mul_left
  apply term_mono
  rw [h₆,Nat.mul_div_cancel_left _ h₁₀]
  rwa [←h₆]

theorem joint_hept_put (hz : 1<z) (hl : z.primeFactors.card=7)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) :
    a (Nat.sqrt z)*Q 2 z^3*a z≤∏ r∈z.primeFactors,jointHept z r := by
  unfold jointHept
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  exact le_trans (le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (joint_hept_binary hz ha) _) (joint_hept_lower hl hm))

end A211384Rounding
#print axioms A211384Rounding.joint_hept_lower
#print axioms A211384Rounding.joint_hept_put
