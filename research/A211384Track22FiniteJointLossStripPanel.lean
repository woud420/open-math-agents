import A211384Track22FiniteJointLossStripTriple

/-!
# Outside a seven-prime interval the entire tail fits in the three lower endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointPanel (x : Nat) :=
  RungPanel (5*x) 5 58 6

def jointNear (x : Nat) :=
  rungBand (5*x) 5 \ rungBand (5*x) 404

def jointRest (x : Nat) := min (Nat.sqrt (5*x)) (x/9)

theorem joint_panel_far (he : ¬JointPanel x) :
    ¬RungPanel (5*x) 404 9 6 := by
  rintro ⟨e,⟨h₁,h₂⟩,h₃⟩
  apply he
  refine ⟨e,⟨?_,?_⟩,h₃⟩
  · intro r hr
    have := h₁ _ hr
    exact ⟨this.1,by omega⟩
  intro r hr s hs
  have := h₂ _ hr _ hs
  omega

theorem joint_panel_near (he : ¬JointPanel x) :
    (jointNear x).card≤6 ∧ JointFloor x 7 (jointNear x) := by
  have hh : JointFloor x 7 (jointNear x) :=
    fun _ hr=>joint_peel_floor x _ (Finset.mem_sdiff.mp hr).1
  refine ⟨?_,hh⟩
  by_contra! ht
  apply he
  refine ⟨jointNear x,⟨?_,?_⟩,ht⟩
  · intro r hr
    obtain ⟨hs,hl⟩ := hh _ hr
    obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hs
    exact ⟨⟨prime_iff.mpr hm,hd⟩,by omega⟩
  intro r hr s hs
  have hv := (Finset.mem_sdiff.mp hr).2
  have hr' := hh r hr
  have hs' := (hh s hs).2
  have hl : ¬404<r := fun ht=>hv (Finset.mem_filter.mpr ⟨hr'.1,ht⟩)
  omega

theorem Prior.joint_panel_cost (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (he : ¬JointPanel x) :
    36*a (jointRest x)*(rungLoss (5*x) 3 404)≤a (x/9)^3 := by
  have ht := h.joint_strip_tail hn hx (joint_panel_far he)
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
#print axioms A211384Rounding.joint_panel_far
#print axioms A211384Rounding.joint_panel_near
#print axioms A211384Rounding.Prior.joint_panel_cost
