import A211384Track22FiniteGreedyOriginLabels

/-!
# Uniform distinct private primes with an arbitrary polynomial cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginRateObstacle (p q z c m : Nat) :=
  OriginObstacle p q z (originRateCut z) c (originRate z) m

theorem Peak.origin_rate_obstacle (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hn : ¬Nat.Prime z) (hb : 72≤jointBits z)
    (hc : 0<c) (hm : 0<m) (he : (2*(c*m))^2≤a (z-1)) :
    OriginRateObstacle p q z c m := by
  obtain ⟨h₁,h₂⟩ := origin_scale_limits h.base hb
  obtain ⟨l,hl⟩ := h.origin_rate_family hz hs hf hh hb hc hm he
  exact hl.labels h hn (h.step_resets (by omega) (by omega) hs hf).2.2 h₁ h₂

theorem origin_rate_uniform (d : Nat) :
    ∃ w, ∀ p q z c m, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      0<c → 0<m → c*m≤z^d →
      ((test p q z).fits (a (z-1)+2) → OriginRateObstacle p q z c m) ∧
      (¬OriginRateObstacle p q z c m → FailedComposite p q z ∧ Earlier (p*q*z)) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (d+d)
  obtain ⟨v,hv⟩ := joint_scale_uniform 1 1 (by decide) (by decide)
  refine ⟨v+w+27,?_⟩
  intro p q z c m h hz hn hs hh hc hm hcm
  have hb := (hv 0 0 z (by omega) (by decide) (by decide)).1
  have hu := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left z
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  have he : (2*(c*m))^2≤a (z-1) := by
    apply le_trans _ (le_trans hu
      (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self h.base;omega)))
    rw [Nat.mul_pow,Nat.one_mul,Nat.pow_add,Nat.pow_two (c*m)]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul hcm hcm)
  have h₀ := fun hf=>h.origin_rate_obstacle (by omega) hs hf hh hn hb hc hm he
  exact ⟨h₀,fun h'=>h.test_descent (by omega) hn (fun hf=>h' (h₀ hf))⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_rate_obstacle
#print axioms A211384Rounding.origin_rate_uniform
