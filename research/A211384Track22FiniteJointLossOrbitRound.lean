import A211384Track22FiniteJointLossOrbitCycleDrop

/-!
# Two different powers have nearby normalized values
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_round_close
    (hb : 0<b) (hc : 0<c) (hl : b≤x) (hr : c≤y)
    (he : 100*x/b=100*y/c) :
    100*(x*c)≤101*(y*b) ∧ 100*(y*b)≤101*(x*c) := by
  have h₁ := Nat.mul_div_le (100*x) b
  have h₂ := Nat.mul_div_le (100*y) c
  have h₃ := Nat.lt_mul_div_succ (100*x) hb
  have h₄ := Nat.lt_mul_div_succ (100*y) hc
  rw [he] at h₁ h₃
  rw [Nat.mul_add,Nat.mul_one] at h₃ h₄
  have h₅ := Nat.mul_lt_mul_of_pos_right h₃ hc
  have h₆ := Nat.mul_lt_mul_of_pos_right h₄ hb
  have h₇ := Nat.mul_le_mul_right b h₂
  have h₈ := Nat.mul_le_mul_right c h₁
  rw [Nat.add_mul,show b*(100*y/c)*c=c*(100*y/c)*b by ac_rfl] at h₅
  rw [Nat.add_mul,show c*(100*y/c)*b=b*(100*y/c)*c by ac_rfl] at h₆
  rw [Nat.mul_assoc 100] at h₅ h₆ h₇ h₈
  have h₉ := Nat.mul_le_mul_right b hr
  have h₁₀ := Nat.mul_le_mul_right c hl
  rw [Nat.mul_comm b c] at h₅ h₁₀
  omega

theorem joint_orbit_round (_hp : 1<p) (hr : 1<r) :
    ∃ i j, i<j ∧ 100*p^i/r^(Nat.log r (p^i))=100*p^j/r^(Nat.log r (p^j)) := by
  let f := fun i=>100*p^i/r^(Nat.log r (p^i))
  have hh : Set.MapsTo f (↑(Finset.range (100*r+1))) (↑(Finset.range (100*r))) := by
    intro i _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0<r))).mpr
    have ht := Nat.lt_pow_succ_log_self hr (p^i)
    rw [Nat.pow_succ,Nat.mul_comm _ r] at ht
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht (by decide)
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.range (100*r)).card<(Finset.range (100*r+1)).card) hh
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,he⟩
  exact ⟨j,i,h,he.symm⟩

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_round_close
#print axioms A211384Rounding.joint_orbit_round
