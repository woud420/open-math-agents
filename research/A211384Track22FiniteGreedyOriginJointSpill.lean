import A211384Track22FiniteGreedyOriginJointRoute

/-!
# A fixed-power common earlier multiplier unless one side admits a wide family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginHighPair (p q z c s t : Nat) :=
  ∃ i j x, a (z-1)<x^originJointExponent p q s t ∧
    OriginSideBill p q z c (originCommonPair z) s i x ∧
    OriginSideBill q p z c (originCommonPair z) t j x ∧
    x∣residual (requirement p q z) (c*originCommonPair z) ∧
    ∀ u,CornerIndex z u → i∣u → j∣u → x∣residual (lossDiv p q u) (c*originCommonPair z)

theorem Peak.origin_joint_spill (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^8≤a (z-1))
    (ho : OriginThinSide p q z c s) (ho' : OriginThinSide q p z c t) :
    OriginHighPair p q z c s t := by
  obtain ⟨⟨i,j⟩,hw,hx⟩ := h.origin_joint_single hz hs hf hh hn hu hc he ho ho'
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨hi,hj⟩ := origin_surface_row hz' hw
  obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hw
  refine ⟨i,j,_,hx,origin_side_bill hp (by omega) hz' hi' hj (Nat.dvd_mul_right ..),?_,
    origin_cell_top hp (by omega) hz' hi hj (Nat.dvd_mul_right ..) _,
    fun _ hm hi₁ hj₁=>origin_cell_old (by omega) (by omega) hi.1 hj.1 hm hi₁ hj₁
      (Nat.dvd_mul_right ..) _⟩
  rw [origin_cell_swap]
  exact origin_side_bill hq (by omega) hz' hj' hi (Nat.dvd_mul_right ..)

theorem Peak.origin_joint_spill_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^8≤a (z-1))
    (ho : ¬OriginWide p z (originSmallPair z) s) (ho' : ¬OriginWide q z (originSmallPair z) t)
    (hv : ¬OriginHighPair p q z c s t) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hn (fun hf=>hv (h.origin_joint_spill hz hs hf hh hn hu hc he
    (origin_thin (Nat.zero_lt_of_lt h.pair.left.large) (by omega) ho _)
    (origin_thin (Nat.zero_lt_of_lt h.pair.right.large) (by omega) ho' _)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_joint_spill
#print axioms A211384Rounding.Peak.origin_joint_spill_descent
