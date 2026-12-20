import A211384Track22FiniteGreedyOriginStep

/-!
# A common earlier prime power that survives both tails
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_joint_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    0<originJoint p q z d i j :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))))

def OriginPair (p q z k b c i j : Nat) :=
  CornerIndex z i ∧ CornerIndex z j ∧ c∣cornerNew p q z i j ∧
  OriginStep p q z k b c i ∧ OriginStep q p z k b c j ∧
  ((Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j)) ∨
   (CornerIndex z (Nat.lcm i j) ∧ c∣lossDiv p q (Nat.lcm i j)))

theorem origin_double (hp : 3≤p) (hq : 3≤q) (hi : CornerIndex z i)
    (hj : CornerIndex z j) (hb : 0<b) (hc : b<c)
    (hv : c∣originJoint p q z (originGrant p q z k d) i j) :
    c∣residual (requirement p q z) d ∧ OriginPair p q z k b c i j := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hh := Nat.dvd_trans hv (Nat.gcd_dvd_left ..)
  have hl := Nat.dvd_trans hh (residual_dvd ..)
  have hr := corner_raw_need (by omega : 0<p) (by omega : 0<q) hz hi hj
  have hs : 0<requirement p q z := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos (by omega : 0<p) hz))
      (positive (Nat.mul_pos (by omega : 0<q) hz)))
  refine ⟨Nat.dvd_trans hh (corner_restrict (Nat.pos_of_dvd_of_pos hr hs) hs hr
    (Nat.dvd_mul_right ..)),hi,hj,Nat.dvd_trans hv (Nat.gcd_dvd_right ..),?_,?_,?_⟩
  · exact origin_step hp hi hb hc (Nat.dvd_trans hv
      (origin_joint_left (by omega) (by omega) hz hi hj (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)))
  · rw [origin_joint_swap] at hv
    exact origin_step hq hj hb hc (Nat.dvd_trans hv
      (origin_joint_left (by omega) (by omega) hz hj hi (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)))
  by_cases he : Nat.lcm i j=z
  · exact Or.inl ⟨he,(hi.sep hj he).2.2⟩
  have he₁ := Nat.lcm_dvd hi.2.2 hj.2.2
  have he₂ := Nat.le_of_dvd hz he₁
  have he₃ := Nat.lcm_pos hi.1 hj.1
  exact Or.inr ⟨⟨he₃,by omega,he₁⟩,Nat.dvd_trans hl (corner_earlier (by omega) (by omega)
    hi.1 hj.1 he₃ (by omega) he₁ (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_joint_pos
#print axioms A211384Rounding.origin_double
