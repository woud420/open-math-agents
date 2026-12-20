import A211384Track22FiniteGreedyOriginBalance

/-!
# A supported family with one incomparable greedy index per deleted prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_selected (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hn : ¬Nat.Prime z) (hg : JointScale p q z r b) (hb : b≤originPrivateLimit z r)
    (hc : 0<c) (hm : 0<m) (he : (2*(c*m))^4≤a (z-1)) :
    OriginAntichain p q z (originExpenses p q z c) b (originRate z) m := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ha,hb'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hi := Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨hj,h₁,h₂,hr,h₃,_⟩ := show JointScale p q z r b from hg
  have hu := joint_surge_room he (h.before.origin_chain_price hi h.base hj)
    (h.before.joint_budget h.pair.left (corner_four_lift hv _) h.base hi h₁ h₃)
    (h.before.joint_budget h.pair.right (corner_four_lift hv _) h.base hi h₂ h₃)
  have h₀ : 2*(m*originRate z^(primeRows z).card*originExpenses p q z c)
      ≤ a (z-1) := le_trans (Nat.le_of_eq (by unfold originExpenses;ac_rfl)) hu
  have h₁ : m*originRate z^(primeRows z).card*originExpenses p q z c
      ≤ slots p q z := by omega
  have hd := origin_exp_pos hp hq hz' hc
  suffices hh' : ∃ l, OriginFamily p q z (originExpenses p q z c) (originRate z) m l by
    obtain ⟨l,hl⟩ := hh'
    exact hl.antichain h hn hb' hg (origin_chain_balance h.base hj hr hb).1
  apply origin_family_count h.pair.left h.pair.right hz' ha hb' hd (Nat.two_pow_pos _) hm
  have hu := requirement_pos hp hq hz'
  have hv := (residual_spec hu).mp (Nat.dvd_refl
    (residual (requirement p q z) (originExpenses p q z c)))
  apply Nat.lt_of_mul_lt_mul_right (a:=originExpenses p q z c)
  apply lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.mul_le_mul_right (cornerNum p q z) h₁)
      (corner_num_slots h.pair.left.large h.pair.right.large hz').1) _)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu) hd) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_selected
