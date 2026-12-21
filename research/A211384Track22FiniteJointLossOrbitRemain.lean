import A211384Track22FiniteJointLossOrbitLow

/-!
# Residual binary factors from two different pairings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_one_low (h : Prior n) (hr : ¬2∣r)
    (hl : 5≤p) (_hi : p<r) (hx : 0<x) (hd : d=p*(r*x)) (hn : d≤n) :
    Q (spanRoom p) (2*x)*a (2*(r*x))≤a (d-1) := by
  have h₀ := Nat.mul_pos (by omega : 0<r) hx
  have h₁ := Nat.mul_le_mul_right (r*x) hl
  rw [←hd] at h₁
  unfold spanRoom
  split
  · rw [Q,Nat.one_mul,Nat.div_self (positive (by omega)),Nat.one_mul]
    exact term_mono (by omega)
  exact h.origin_join (by decide) (by omega) (by omega : 0<r) (.inr hr)
    (by rw [Nat.mul_left_comm r 2]) (by rw [Nat.mul_left_comm r 2];omega) (by omega)

theorem Prior.joint_orbit_remain (h : Prior n) (hr : ¬2∣r) (ht : ¬2∣t)
    (hl : 5≤p) (hi : p<r) (hj : r<s) (hk : s<t)
    (hx : 0<x) (hd : d=p*(r*(s*(t*x)))) (hn : d≤n) :
    Q (jointOrbitRoom p) (2*(s*(t*x)))*Q (jointOrbitRoom p) (2*(r*(t*x)))*
      Q (spanRoom p) (2*(r*(s*x)))*a (2*(r*(s*(t*x))))≤a (d-1) := by
  have h₁ := Nat.mul_pos (by omega : 0<t) hx
  have h₂ := Nat.mul_pos (by omega : 0<r) h₁
  have h₃ := Nat.mul_pos (by omega : 0<s) h₁
  unfold jointOrbitRoom
  split
  · rw [show Q 1 (2*(s*(t*x)))=1 by rw [Q,Nat.one_mul,Nat.div_self (positive (by omega))],
      show Q 1 (2*(r*(t*x)))=1 by rw [Q,Nat.one_mul,Nat.div_self (positive (by omega))],
      Nat.one_mul]
    have hh := h.joint_orbit_one_low ht hl (by omega)
      (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx))
      (by rw [hd];ac_rfl) hn
    exact le_trans (le_of_eq (by ac_rfl)) hh
  next he =>
    rw [show spanRoom p=2 by unfold spanRoom;split <;> omega]
    exact h.joint_orbit_three_low hr (by omega) hi hj hk hx hd hn

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_one_low
#print axioms A211384Rounding.Prior.joint_orbit_remain
