import A211384Track22FiniteReturnCommonPair

/-!
# No two contributing removals on one side can coincide or have separated intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnCommon.exch (h : ReturnCommon p q z b r s u v) :
    ReturnCommon p q z b s r v u := by
  obtain ⟨hr,hs,hu,hv,hr',hs',hu',hv',h₁,h₂,hd⟩ := h
  exact ⟨hs,hr,hv,hu,hs',hr',hv',hu',h₂,h₁,by rwa [Nat.lcm_comm]⟩

theorem ReturnCommon.symm (h : ReturnCommon p q z b r s u v) :
    ReturnCommon q p z b u v r s := by
  obtain ⟨hr,hs,hu,hv,hr',hs',hu',hv',h₁,h₂,hd⟩ := h
  rw [joint_cell_swap] at h₁ h₂
  rw [joint_cell_swap,joint_cell_swap p] at hd
  exact ⟨hu,hv,hr,hs,hu',hv',hr',hs',h₁,h₂,hd⟩

theorem ReturnCommon.side (h : ReturnCommon p q z b r s u v)
    (hp : 1<p) (hq : 1<q) :
    jointCell p q z r u∣Q p (z/r) := by
  obtain ⟨hr,_,hu,_,_⟩ := h
  have hi := Nat.zero_lt_of_lt hp
  have hj := Nat.zero_lt_of_lt hq
  exact Nat.dvd_trans (corner_raw_direct hi hj (joint_index hr).1 (joint_index hu).1
    (joint_index hr).2.2 (joint_index hu).2.2 (joint_index hu).2.1) (residual_dvd ..)

theorem ReturnCommon.compact (htt : ReturnCommon p q z b r s u v)
    (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hy : a (z-1)<6*b) :
    r≠s ∧ ¬ReturnEdge p r s := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have h₁ := htt.side hp hq
  have h₂ := htt.exch.side hp hq
  obtain ⟨hr,ht,_,_,hr',_,_,_,_,_,hd⟩ := htt
  have h₃ := h.return_six_cut hz hc hs hf hr
  have h₄ := h.return_six_cut hz hc hs hf ht
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq))
  have hp' := Nat.zero_lt_of_lt hp
  constructor
  · rintro rfl
    exact Nat.not_lt_of_ge (return_cut_bill hr hr' h₃ hp' (Nat.dvd_trans hd (Nat.lcm_dvd h₁ h₂))) hy
  intro he
  have hj := Nat.dvd_trans hd (Nat.lcm_dvd (Nat.dvd_mul_right_of_dvd h₁ _)
    (Nat.dvd_mul_left_of_dvd h₂ _))
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (q_pos hp' (tie_mass_div hr).1)
    (q_pos hp' (tie_mass_div ht).1)) hj
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left 6 h₅)
    (h.before.return_two_rises hz hc hn hp hr ht h₃ h₄ he)) hy

end A211384Rounding
#print axioms A211384Rounding.ReturnCommon.exch
#print axioms A211384Rounding.ReturnCommon.symm
#print axioms A211384Rounding.ReturnCommon.side
#print axioms A211384Rounding.ReturnCommon.compact
