import A211384Track22FiniteJointLossStripPanel

/-!
# Seven nearby terminal prime divisors are needed independently of the size of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_panel_product (x : Nat) :
    (∏ r∈rungBand (5*x) 5,jointCharges x r)=
      rungLoss (5*x) 3 404*(∏ r∈jointNear x,jointCharges x r) := by
  have hh : rungBand (5*x) 404⊆rungBand (5*x) 5 := by
    intro r hr
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr,by omega⟩
  rw [Nat.mul_comm (rungLoss ..)]
  exact (Finset.prod_sdiff (f:=jointCharges x) hh).symm

theorem Prior.joint_panel_bound (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (he : ¬JointPanel x) :
    36*(a (jointRest x)*(∏ r∈rungBand (5*x) 5,jointCharges x r))*a (6*x)^2 ≤
      (a (5*x)*a (3*x))*(a (15*x-1)^2 * a x) := by
  obtain ⟨ht,hf⟩ := joint_panel_near he
  rw [joint_panel_product,Nat.mul_assoc,
    show 36*(a (jointRest x)*(rungLoss (5*x) 3 404*(∏ r∈jointNear x,jointCharges x r))*
      a (6*x)^2)=(36*a (jointRest x)*rungLoss (5*x) 3 404)*
      (∏ r∈jointNear x,jointCharges x r)*a (6*x)^2 by ac_rfl]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (h.joint_panel_cost hn hx he))) (h.joint_strip_three_bound hn hx hf ht (le_refl _))

theorem Prior.joint_panel_square (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x)) (he : ¬JointPanel x) :
    a (jointRest x)*a (15*x)*(6*(Q 2 (5*x)*Q 2 (3*x)))^2≤(a (15*x-1)^2)^2 := by
  have h₁ := Nat.mul_le_mul_left (a (jointRest x)) (joint_peel_cover (by omega) ho hm)
  rw [←Nat.mul_assoc,Nat.mul_left_comm (a (jointRest x))] at h₁
  have h₂ := h.joint_panel_bound hn hx he
  exact A211384Rounding.joint_peel_square (positive (by omega)) (positive (by omega))
    (positive (by omega)) h₁ h₂ (quot ..) (by rw [quot,show 2*(3*x)=6*x by omega])
    (term_mono (by omega))

theorem Peak.joint_panel (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    JointPanel (z/15) := by
  obtain ⟨x,hx,hb'⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  rw [show z/15=x by omega]
  subst z
  by_contra he
  have hv := positive (show 0<jointRest x from lt_min
    (Nat.sqrt_pos.mpr (by omega)) (by omega))
  have hr := lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hb')
  apply Nat.not_lt_of_ge (h.before.joint_panel_square hn (by omega) ho hm he)
  rw [Nat.pow_two (a (15*x-1)^2)]
  exact Nat.mul_lt_mul_of_lt_of_le (lt_of_lt_of_le h₂ (Nat.le_mul_of_pos_left _ hv))
    (Nat.pow_le_pow_left hr.le _) (Nat.pow_pos (lt_of_lt_of_le (positive (by omega)) hr.le))

end A211384Rounding
#print axioms A211384Rounding.joint_panel_product
#print axioms A211384Rounding.Prior.joint_panel_bound
#print axioms A211384Rounding.Prior.joint_panel_square
#print axioms A211384Rounding.Peak.joint_panel
