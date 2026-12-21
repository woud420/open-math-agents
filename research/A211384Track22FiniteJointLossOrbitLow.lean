import A211384Track22FiniteJointLossOrbitEnd

/-!
# Paying for three binary quotients above twice the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_three_low (h : Prior n) (hr : ¬2∣r)
    (hl : 19≤p) (hi : p<r) (hj : r<s) (hk : s<t)
    (hx : 0<x) (hd : d=p*(r*(s*(t*x)))) (hn : d≤n) :
    Q 2 (2*(s*(t*x)))*Q 2 (2*(r*(t*x)))*Q 2 (2*(r*(s*x)))*a (2*(r*(s*(t*x))))≤a (d-1) := by
  have hx₁ := Nat.mul_pos (by omega : 0<t) hx
  have hx₂ := Nat.mul_pos (by omega : 0<r) hx₁
  have hx₃ := Nat.mul_pos (by omega : 0<s) hx₁
  have hx₄ := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)
  have hx₅ := Nat.mul_pos (by omega : 0<r) hx₃
  have h₁ := Nat.mul_le_mul_right (r*(s*(t*x))) hl
  rw [←hd] at h₁
  have h₂ := Nat.mul_le_mul_right (r*(t*x)) (by omega : 16≤s)
  rw [Nat.mul_left_comm s r] at h₂
  have h₃ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 16≤t)
  rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at h₃
  have h₄ : 2*(r*(s*(t*x)))≤r*(2*(s*(t*x))) := by rw [Nat.mul_left_comm r 2]
  have h₅ : 2*(r*(2*(s*(t*x))))≤(2*t+1)*(2*(r*(s*x))) := by
    rw [Nat.mul_left_comm r 2,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 t,Nat.mul_left_comm t 2,
      Nat.mul_left_comm t r,Nat.mul_left_comm t s]
    omega
  have h₆ : 2*((2*t+1)*(2*(r*(s*x))))≤(4*s+3)*(2*(r*(t*x))) := by
    have h₇ := Nat.mul_le_mul_right (r*x) hk.le
    rw [Nat.mul_left_comm s r,Nat.mul_left_comm t r] at h₇
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc 2 t,Nat.mul_left_comm t 2,
      Nat.mul_left_comm t r,Nat.mul_left_comm t s,Nat.mul_assoc 4 s,Nat.mul_left_comm s 2,
      Nat.mul_left_comm s r]
    omega
  have h₇ : 2*((4*s+3)*(2*(r*(t*x))))≤d-1 := by
    rw [Nat.add_mul,Nat.mul_assoc 4 s,Nat.mul_left_comm s 2,Nat.mul_left_comm s r]
    omega
  have h₈ := h.origin_join (by decide : 0<2) (by omega : 1<2*(s*(t*x)))
    (by omega : 0<r) (.inr hr) h₄ h₅ (by omega)
  have h₉ := h.origin_join (by decide : 0<2) (by omega : 1<2*(r*(s*x)))
    (by omega : 0<2*t+1) (.inr (by omega)) (le_refl _) h₆ (by omega)
  have h₁₀ := h.origin_join (by decide : 0<2) (by omega : 1<2*(r*(t*x)))
    (by omega : 0<4*s+3) (.inr (by omega)) (le_refl _) h₇ (by omega)
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ h₈) h₉)) h₁₀)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_three_low
