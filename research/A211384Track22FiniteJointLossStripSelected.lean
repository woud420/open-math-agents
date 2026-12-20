import A211384Track22FiniteJointLossStripSub

/-!
# Seven neighboring deletions must occur among the selected divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointPanelOn (x : Nat) (e : Finset Nat) :=
  ∃ l⊆e, ScalePacket (5*x) 5 58 l ∧ 6<l.card

theorem joint_panel_select_width {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hc : ¬JointPanelOn x e) : ScaleWidth 9 e 6 := by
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

theorem joint_panel_select_near {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hc : ¬JointPanelOn x e) :
    (e \ (e∩rungBand (5*x) 404)).card≤6 ∧ JointFloor x 7 (e \ (e∩rungBand (5*x) 404)) := by
  have hh : JointFloor x 7 (e \ (e∩rungBand (5*x) 404)) :=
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
  have hl : ¬404<r := fun ht=>hv (Finset.mem_inter.mpr ⟨hu,Finset.mem_filter.mpr ⟨hr'.1,ht⟩⟩)
  omega

theorem Prior.joint_panel_select_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    {e : Finset Nat} (he : e⊆rungBand (5*x) 5) (hc : ¬JointPanelOn x e) :
    36*(a (jointRest x)*(∏ r∈e,jointCharges x r))*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2 * a x) := by
  let l := e∩rungBand (5*x) 404
  have hl : l⊆e := Finset.inter_subset_left
  have hf : l⊆rungBand (5*x) 404 := Finset.inter_subset_right
  have hw := (joint_panel_select_width he hc).inherit hl
  obtain ⟨ht,hu⟩ := joint_panel_select_near he hc
  rw [←Finset.prod_sdiff hl,show
    36*(a (jointRest x)*((∏ r∈e \ l,jointCharges x r)*(∏ r∈l,jointCharges x r)))*a (6*x)^2=
      (36*a (jointRest x)*(∏ r∈l,jointCharges x r))*
      (∏ r∈e \ l,jointCharges x r)*a (6*x)^2 by ac_rfl]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (h.joint_panel_cost_sub hn hx hf hw))) (h.joint_strip_three_bound hn hx hu ht (le_refl _))

end A211384Rounding
#print axioms A211384Rounding.joint_panel_select_width
#print axioms A211384Rounding.joint_panel_select_near
#print axioms A211384Rounding.Prior.joint_panel_select_bound
