import A211384Track22FiniteJointLossTwinBound

/-!
# Sevenfold overlap controlled by tripling three times
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_twin_tail (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 1484) (hw : ScaleWidth 27 e 7) :
    (∏ r∈e,jointCharges x r)^3*a (min (Nat.sqrt (5*x)) (x/11))^6 ≤ a (x/11)^7 := by
  have hl : e⊆(5*x).primeFactors := Finset.Subset.trans he (Finset.filter_subset _ _)
  let f := fun r=>1*((5*x)/r)
  have h₁ : Set.InjOn f e := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hu := rung_sub_image hl (by decide : 1<27) (by decide : 0<1) hw
  have hf : JointFloor x 7 e := fun r hr=>⟨hl hr,by
    have := (Finset.mem_filter.mp (he hr)).2
    omega⟩
  have ha : ∀ i∈e.image f,Removed 3 (5*x) i ∧ 1< i ∧ 27*i≤x/11 := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp (he hs)
    obtain ⟨hh,hh',_⟩ := hf.part hx hs
    have he' := Nat.mul_le_mul_right (5*x/s) (by omega : 1485≤s)
    unfold f
    rw [Nat.one_mul]
    exact ⟨⟨s,prime_iff.mpr (Nat.mem_primeFactors.mp ht).1,by omega,hh'.symm⟩,hh,by omega⟩
  have ht' := hu.roots (b:=min (Nat.sqrt (5*x)) (x/11)) (z:=x/11) (by decide)
    (fun i hi=>⟨Nat.zero_lt_of_lt (ha _ hi).2.1,(ha _ hi).2.2⟩) (by omega)
    (min_le_right _ _) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<5*x) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by decide : 0<3)
      apply le_trans (min_le_left _ _)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁] at ht'
  rw [←Finset.prod_pow]
  apply Nat.le_trans _ ht'
  apply Nat.mul_le_mul_right
  refine Finset.prod_le_prod' (fun s hs=>?_)
  have hi := (ha _ (Finset.mem_image_of_mem f hs)).2
  have hg := h.rung_stretch_cost (k:=3) threePrime hi.1
    (by change 27*f s<n;omega)
  simpa [f,rungStretch,jointCharges] using hg


def jointTwinRest (x : Nat) := min (Nat.sqrt (5*x)) (x/11)

theorem Prior.joint_twin_far (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 1484) (hw : ScaleWidth 27 e 7) :
    36*a (jointTwinRest x)*(∏ r∈e,jointCharges x r)≤a (x/11)^3 := by
  have ht := h.joint_twin_tail hn hx he hw
  have hv : 8≤jointTwinRest x := le_min (Nat.le_sqrt.mpr (by omega)) (by omega)
  have hu : 11≤a (jointTwinRest x) := by
    exact le_trans (by decide : 11≤a 8) (term_mono hv)
  apply (Nat.pow_le_pow_iff_left (by decide : (3:Nat)≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  have hw' : 36^3≤a (jointTwinRest x)^5 := le_trans (by decide : 36^3≤11^5) (Nat.pow_le_pow_left hu _)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw')) ?_
  rw [←Nat.pow_add,Nat.mul_comm]
  rw [show 5+3=6+2 by decide,Nat.pow_add,←Nat.mul_assoc]
  rw [show 3*3=7+2 by decide, Nat.pow_add]
  exact Nat.mul_le_mul ht (Nat.pow_le_pow_left (term_mono (min_le_right _ _)) _)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_twin_tail
#print axioms A211384Rounding.Prior.joint_twin_far
