import A211384Track22OrbitStrideFactor
import A211384Track22JointProject

/-!
# The exceptional factor covers quotients starting at the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_center (h : Peak p q (r*x)) (hr : 1<r)
    (ho : q≠2 ∨ ¬2∣r) (hx : 0<x) (hm : m*r≤p) :
    Q m (q*(r*x))*a (r*x)≤a (p*x) := by
  have hq := h.pair.right.large
  have h₁ := Nat.mul_le_mul_right (a (p*x)) (h.symm.joint_project hr ho hx)
  rw [quot] at h₁
  have h₂ : m*(q*(r*x))≤q*(p*x) := by
    rw [Nat.mul_left_comm,←Nat.mul_assoc m]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
  have h₃ := Nat.mul_le_mul_right (a (r*x)) (Nat.le_trans (term_mono h₂) h₁)
  rw [Nat.mul_right_comm (Q q _),quot,←quot m,Nat.mul_right_comm (Q m _),
    Nat.mul_comm (a (q*_))] at h₃
  exact Nat.le_of_mul_le_mul_right h₃
    (positive (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hx)))

theorem Peak.orbit_center_factor (h : Peak p q (r*x)) (hr : 1<r)
    (ho : q≠2 ∨ ¬2∣r) (hx : 0<x) (hm : m*r≤p) :
    Q m (q*(r*x))≤cofaceFree p (r*x) x := by
  have hz := h.base
  have ht := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (p*x)) (a (r*x)))
  have hi := Nat.le_trans (Nat.mul_le_mul_left _ ht) (h.orbit_center hr ho hx hm)
  have hp := h.pair.left.large
  apply Nat.le_of_mul_le_mul_right _
    (Nat.gcd_pos_of_pos_left (a (r*x)) (positive (Nat.mul_pos (by omega : 0<p) hx)))
  rwa [cofaceFree,residual_mul]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center
#print axioms A211384Rounding.Peak.orbit_center_factor
