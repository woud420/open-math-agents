import A211384Track22FiniteJointLossOrbitWidth

/-!
# Shifting the three largest charges into one interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_top (h : Prior n)
    (hp : IsPrime p) (hu : IsPrime u) (hl : 5≤p) (hi : p<t) (hj : t<u)
    (hx : 0<x) (hd : d=p*(t*(u*x))) (hn : d≤n)
    (hm : 0<m) (ht : 2*(p*m)<t) :
    Q p (2*(u*x))*Q p (2*(t*x))*a (m*(2*(u*x)))≤a (d-1) := by
  have ho := odd_prime_not_even hp (by omega)
  have hu' := odd_prime_not_even hu (by omega)
  have ht₀ := Nat.mul_pos (by omega : 0<t) hx
  have hu₀ := Nat.mul_pos (by omega : 0<u) hx
  have ht₁ := Nat.mul_pos (by omega : 0<p) ht₀
  have h₁ := Nat.mul_lt_mul_of_pos_right (by omega : 2*(u/2)<u) ht₁
  rw [Nat.mul_assoc,Nat.mul_left_comm u p,Nat.mul_left_comm u t,←hd,
    Nat.mul_left_comm (u/2) p,Nat.mul_left_comm 2 p,Nat.mul_left_comm 2 (u/2)] at h₁
  have h₂ := Nat.mul_le_mul_right u ht
  have h₃ := Nat.mul_le_mul_right t (show u≤2*(u/2)+1 by omega)
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_comm t u] at h₂
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₃
  have h₄ : p*(m*(2*(u*x)))≤u/2*(2*(t*x)) := by
    have h₅ := Nat.mul_le_mul_right x (by omega : p*m*u≤(u/2)*t)
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_left 2 h₅) (le_of_eq (by ac_rfl)))
  have h₆ := Nat.le_mul_of_pos_left (u/2*(2*(t*x))) (by omega : 0<p)
  rw [Nat.mul_comm (Q ..),Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (h.origin_join (by omega : 0<p)
    (by omega : 1<2*(u*x)) hm (.inl ho) (le_refl _) h₄ (by omega)))
    (h.origin_join (by omega : 0<p) (by omega : 1<2*(t*x)) (by omega : 0<u/2) (.inl ho)
      (le_refl _) (by omega) (by omega))

theorem Prior.joint_orbit_three (h : Prior n)
    (hp : IsPrime p) (hu : IsPrime u) (hl : 5≤p) (hi : p<t) (hj : t<u)
    (hx : 0<x) (hd : d=p*(t*(u*(v*x)))) (hn : d≤n)
    (hm : 0<m) (ht : 2*(p*m)<t) (hv : p*t≤m*v) :
    Q p (2*(u*(v*x)))*Q p (2*(t*(v*x)))*Q p (2*(t*(u*x)))≤a (d-1) := by
  have hv' : 0<v := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<t)) hv)
  have h₁ := h.joint_orbit_top hp hu hl hi hj (Nat.mul_pos hv' hx) hd hn hm ht
  have h₂ := Nat.mul_le_mul_right (2*(u*x)) hv
  have h₃ : p*(2*(t*(u*x)))≤m*(2*(u*(v*x))) := by
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₂ (le_of_eq (by ac_rfl)))
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_mul_of_pos_right _
    (positive (by repeat' first | apply Nat.mul_pos | omega))) (le_trans (quot ..).le (term_mono h₃)))) h₁

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_top
#print axioms A211384Rounding.Prior.joint_orbit_three
