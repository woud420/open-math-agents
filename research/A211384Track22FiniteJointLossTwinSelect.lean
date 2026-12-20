import A211384Track22FiniteJointLossTwinTail

/-!
# Seven selected rows at a time plus a tail
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointTwinPanel (x : Nat) (e : Finset Nat) :=
  ∃ l⊆e, ScalePacket (5*x) 5 213 l ∧ 7<l.card

theorem joint_twin_select_width {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hc : ¬JointTwinPanel x e) : ScaleWidth 27 e 7 := by
  intro i _
  by_contra! hh
  apply hc
  refine ⟨_,Finset.filter_subset _ _,⟨?_,?_⟩,hh⟩
  · intro r hr
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp (he (Finset.mem_filter.mp hr).1)
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ha
    exact ⟨⟨prime_iff.mpr hp,hd⟩,hb⟩
  intro r hr s hs
  have := (Finset.mem_filter.mp hr).2
  have := (Finset.mem_filter.mp hs).2
  omega

theorem joint_twin_select_near {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hc : ¬JointTwinPanel x e) :
    (e \ (e∩rungBand (5*x) 1484)).card≤7 ∧ JointFloor x 7 (e \ (e∩rungBand (5*x) 1484)) := by
  have hh : JointFloor x 7 (e \ (e∩rungBand (5*x) 1484)) :=
    fun _ hr=>joint_peel_floor x _ (he (Finset.mem_sdiff.mp hr).1)
  refine ⟨?_,hh⟩
  by_contra! ht
  apply hc
  refine ⟨_,Finset.sdiff_subset,⟨?_,?_⟩,ht⟩
  · intro r hr
    obtain ⟨hs,hl⟩ := hh _ hr
    obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hs
    exact ⟨⟨prime_iff.mpr hm,hd⟩,by omega⟩
  intro r hr s hs
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hr
  have hr' := hh r hr
  have hs' := (hh s hs).2
  have hl : ¬1484<r := fun ht=>hv (Finset.mem_inter.mpr ⟨hu,Finset.mem_filter.mpr ⟨hr'.1,ht⟩⟩)
  omega

theorem Prior.joint_twin_select_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 5) (hc : ¬JointTwinPanel x e) :
    36*(a (jointTwinRest x)*(∏ r∈e,jointCharges x r))*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2*a (2*x)) := by
  let l := e∩rungBand (5*x) 1484
  have hl : l⊆e := Finset.inter_subset_left
  have hf : l⊆rungBand (5*x) 1484 := Finset.inter_subset_right
  have hw := (joint_twin_select_width he hc).inherit hl
  obtain ⟨ht,hu⟩ := joint_twin_select_near he hc
  rw [←Finset.prod_sdiff hl,show
    36*(a (jointTwinRest x)*((∏ r∈e \ l,jointCharges x r)*(∏ r∈l,jointCharges x r)))*a (6*x)^2=
      (36*a (jointTwinRest x)*(∏ r∈l,jointCharges x r))*
      (∏ r∈e \ l,jointCharges x r)*a (6*x)^2 by ac_rfl]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (h.joint_twin_far hn hx hf hw))) (h.joint_twin_bound hn hx hu ht (le_refl _))

end A211384Rounding
#print axioms A211384Rounding.joint_twin_select_width
#print axioms A211384Rounding.joint_twin_select_near
#print axioms A211384Rounding.Prior.joint_twin_select_bound
