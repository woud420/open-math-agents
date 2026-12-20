import A211384Track22FiniteGreedyOriginDepth

/-!
# A narrow family forces a genuine large surviving greedy multiplier near the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCommon (z : Nat) := Nat.lcmUpto (originSmall z)

theorem Peak.origin_mass (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThin p z (originCancel p q z c) (originCommon z) s) :
    a (z-1)<originCloseCost p z (originCancel p q z c) (originCommon z) (originRadius p s)^4 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  have ht := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  let k := originRadius p s
  let b := originCommon z
  let d := originCancel p q z c
  have hb : 0<b := Nat.lcmUpto_pos _
  have hs₁ := origin_debit hp hq' hz' (Nat.le_of_lt Nat.lt_log2_self) ht c b k
  have hs₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb) (Nat.mul_pos hc
    (Nat.mul_pos (origin_deep_pos hp' hz' d b k) (origin_close_pos hp' hz' d b k)))) hs₁
  have hs₃ := le_trans (corner_slot_limit hp.large hq.large hz') hs₂
  by_contra! h₀
  have hs₄ := joint_surge_room (h.before.origin_small hv h.base hu) he
    (h.before.origin_deep_cost hp h.base hv hn ho) h₀
  apply Nat.not_lt_of_ge _ (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 hs₃))
  rw [Nat.mul_left_comm 2,←Nat.mul_assoc 2]
  exact hs₄

def originExponent (p s : Nat) := 4*(originHeight p s*s)

theorem Peak.origin_large (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThin p z (originCancel p q z c) (originCommon z) s) :
    ∃ i∈originClose p z (originCancel p q z c) (originCommon z) (originRadius p s),
      a (z-1)<originExtra p z (originCancel p q z c) (originCommon z) i^originExponent p s := by
  by_contra! he'
  exact Nat.not_lt_of_ge (origin_product_capacity
    (ho.near (by omega) (origin_radius p s)) (positive (by omega)) he')
    (h.origin_mass hz hs hf hh hn hu hc he ho)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_mass
#print axioms A211384Rounding.Peak.origin_large
