import A211384Track22FiniteJointLossMild5Bridge

/-!
# Pairing the last two projected charges before multiplication by five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMild5Pair (p q r u v : Nat) :=
  ∃ k j m, 0<k ∧ 0<j ∧ 0<m ∧ (¬2∣k ∨ ¬2∣j) ∧ k≤7 ∧ j≤7 ∧ 5*j<u ∧ 5*k<v ∧
    m*q<p ∧ 5*p*r≤k*(m*q)*u ∧ 5*p*r≤j*(m*q)*v

theorem joint_mild5_high (hi : i∣x) (ha : 5*m< i)
    (hb : 2*m≤x/i) (hp : k≤2*p) :
    m*(5*p*(x/i))+k*m≤p*x := by
  have hh := Nat.mul_le_mul_right (x/i) (show 5*m+1≤ i from ha)
  rw [Nat.succ_mul,Nat.mul_div_cancel' hi] at hh
  have hj := Nat.mul_le_mul_left p hh
  rw [Nat.mul_add] at hj
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.add_le_add_left (show k*m≤p*(x/i) from le_trans (Nat.mul_le_mul_right _ hp) (le_trans
      (le_of_eq (show 2*p*m=p*(2*m) by ring)) (Nat.mul_le_mul_left _ hb))) _) hj)

theorem joint_mild5_le (hx : 0<x) (hi : i∣x) (hr : r∣x)
    (hv : 5*p*r≤k*(m*q)*i) :
    5*p*(x/i)≤k*(m*(q*(x/r))) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hi hx) (Nat.pos_of_dvd_of_pos hr hx))
  calc
    i*r*(5*p*(x/i)) = 5*p*r*(i*(x/i)) := by ac_rfl
    _ ≤ k*(m*q)*i*(r*(x/r)) := by
      rw [Nat.mul_div_cancel' hi,Nat.mul_div_cancel' hr]
      exact Nat.mul_le_mul_right _ hv
    _ = _ := by ac_rfl

theorem Prior.joint_mild5_pair (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (hr : r∣x) (hu : u∣x) (hv : v∣x) (ho : ¬2∣r) (hp : 5≤p) (hl : p<r)
    (ha : 1<q*(x/r)) (hb : 14≤x/u) (hc : 14≤x/v) (he : JointMild5Pair p q r u v) :
    JointMild5Total p q x r u v := by
  obtain ⟨k,j,m,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := he
  have hu' := Nat.le_mul_of_pos_right (5*p) (by omega : 0<x/u)
  have hv' := Nat.le_mul_of_pos_right (5*p) (by omega : 0<x/v)
  apply h.joint_mild_bridge hx hn hr ha ho (by omega) h₃ h₉
  apply h.span_cover h₁ h₂ h₄ (by omega) (by omega)
    (joint_mild5_le hx hu hr h₁₀) (joint_mild5_le hx hv hr h₁₁)
    (joint_mild5_high hu h₇ (by omega) (by omega)) _ hn
  rw [Nat.mul_comm k j]
  exact joint_mild5_high hv h₈ (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.joint_mild5_high
#print axioms A211384Rounding.joint_mild5_le
#print axioms A211384Rounding.Prior.joint_mild5_pair
