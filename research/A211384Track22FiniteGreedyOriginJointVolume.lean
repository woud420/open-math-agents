import A211384Track22FiniteGreedyOriginJointBudget

/-!
# The mass of the shallow rectangle exceeds a fourth root of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginThinSide (p q z c s : Nat) :=
  OriginThin p z (originCancel p q z c) (originCommonPair z) s

def originVolume (p q z c b s t : Nat) :=
  ∏ w∈originSurface p q z c b s t,originCell p q z (originJointPool p q z c b s t) b w

theorem origin_volume_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) (c b s t : Nat) :
    0<originVolume p q z c b s t := by
  apply Finset.prod_pos
  rintro ⟨i,j⟩ hw
  obtain ⟨hi,hj⟩ := origin_surface_row hz hw
  exact origin_cell_pos hp hq hi.1 hj.1 _ _ _

theorem Peak.origin_volume (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^8≤a (z-1))
    (ho : OriginThinSide p q z c s) (ho' : OriginThinSide q p z c t) :
    a (z-1)<originVolume p q z c (originCommonPair z) s t^4 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ht,ht'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  let b := originCommonPair z
  have hb : 0<b := Nat.lcmUpto_pos _
  have hd : 0<originJointPool p q z c b s t := Nat.mul_pos hc
    (Nat.mul_pos (origin_deep_pos hp' hz' _ _ _) (origin_deep_pos hq' hz' _ _ _))
  have h₁ := (origin_surface_paid hp.large hq.large hz' c b s t).top hp hq hz' ht ht'
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb)
    (origin_volume_pos hp' hq' hz' c b s t)) hd) h₁
  have h₃ := le_trans (corner_slot_limit hp.large hq.large hz') h₂
  by_contra! h₀
  have h₄ := joint_surge_room (origin_product_eighth he (h.before.origin_small_pair hv h.base hu))
    (h.before.origin_deep_cost hp h.base hv hn ho)
    (h.before.origin_deep_cost hq h.base hv hn ho') h₀
  apply Nat.not_lt_of_ge _ (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 h₃))
  apply le_trans _ h₄
  unfold originJointPool originStorage originVolume
  apply Nat.le_of_eq
  unfold b
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_volume_pos
#print axioms A211384Rounding.Peak.origin_volume
