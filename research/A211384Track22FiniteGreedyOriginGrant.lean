import A211384Track22FiniteGreedyOriginJoint
import A211384Track22FiniteGreedyOriginFourth

/-!
# A single common multiplier charge survives both large prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originGrant (p q z k d : Nat) := d*(originTail p z k*originTail q z k)

theorem Peak.origin_grant (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hd : 0<d) (hb : 0<b) (hr : (2*(b^(2*z.log2-1)*d))^2≤a (z-1)) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ ¬originJoint p q z (originGrant p q z k d) i j∣b := by
  by_contra! he
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hc := origin_joint_cap h.pair.left h.pair.right (by omega) h₁ h₂ he
  have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb) (Nat.mul_pos hd
    (Nat.mul_pos (origin_tail_pos (by omega : 0<p)) (origin_tail_pos (by omega : 0<q))))) hc
  rw [←Nat.mul_assoc] at hg
  have hv := Nat.le_trans (corner_slot_limit h.pair.left.large h.pair.right.large (by omega)) hg
  have h₃ := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have h₄ := (h.high_slot (by omega) hs hf hh).2.1
  exact Nat.not_lt_of_ge hr (origin_two_cost
    (h.before.origin_fourth h.pair.left hz h₃ h₄ hp hm hk ht)
    (h.before.origin_fourth h.pair.right hz h₃ h₄ hq hm hk hu)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ hv)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_grant
