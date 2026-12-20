import A211384Track22FiniteJointLossStripWide

/-!
# The tail estimate for selected prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_strip_tail_sub (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 404) (hw : ScaleWidth 9 e 6) :
    (∏ r∈e,jointCharges x r)^2*a (min (Nat.sqrt (5*x)) (x/9))^5 ≤ a (x/9)^6 := by
  have hl : e⊆(5*x).primeFactors := Finset.Subset.trans he (Finset.filter_subset _ _)
  let f := fun r=>1*((5*x)/r)
  have h₁ : Set.InjOn f e := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hu := rung_sub_image hl (by decide : 1<9) (by decide : 0<1) hw
  have hf : JointFloor x 7 e := fun r hr=>⟨hl hr,by
    have := (Finset.mem_filter.mp (he hr)).2
    omega⟩
  have ha : ∀ i∈e.image f,Removed 3 (5*x) i ∧ 1< i ∧ 9*i≤x/9 := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp (he hs)
    obtain ⟨hh,hh',_⟩ := hf.part hx hs
    have he' := Nat.mul_le_mul_right (5*x/s) (by omega : 405≤s)
    unfold f
    rw [Nat.one_mul]
    exact ⟨⟨s,prime_iff.mpr (Nat.mem_primeFactors.mp ht).1,by omega,hh'.symm⟩,hh,by omega⟩
  have ht' := hu.roots (b:=min (Nat.sqrt (5*x)) (x/9)) (z:=x/9) (by decide)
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
  have hg := h.rung_stretch_cost (k:=2) threePrime hi.1
    (by change 9*f s<n;omega)
  simpa [f,rungStretch,jointCharges] using hg

theorem Prior.joint_panel_cost_sub (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 404) (hw : ScaleWidth 9 e 6) :
    36*a (jointRest x)*(∏ r∈e,jointCharges x r)≤a (x/9)^3 := by
  have ht := h.joint_strip_tail_sub hn hx he hw
  have hv : 8≤jointRest x := le_min (Nat.le_sqrt.mpr (by omega)) (by omega)
  have hu : 11≤a (jointRest x) := by
    exact le_trans (by decide : 11≤a 8) (term_mono hv)
  have hc : 36^2≤a (jointRest x)^3 := le_trans (by decide : 36^2≤11^3)
    (Nat.pow_le_pow_left hu _)
  apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    (by rw [←Nat.pow_add,Nat.mul_comm]; exact ht)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_strip_tail_sub
#print axioms A211384Rounding.Prior.joint_panel_cost_sub
