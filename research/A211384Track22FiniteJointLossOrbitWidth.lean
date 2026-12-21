import A211384Track22FiniteJointLossOrbitSpare

/-!
# The two smallest remaining charges plus the doubled base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_width (h : Prior n)
    (hr : IsPrime r) (hl : 5≤p) (hi : p<r) (hj : r<s) (hs : p+4≤s)
    (hx : 0<x) (hd : d=p*(r*(s*x))) (hn : d≤n) :
    Q p (2*(s*x))*Q p (2*(r*x))*a (2*(r*x)) ≤
      a (d-1)*Q 2 (2*(s*x)) := by
  have ho := odd_prime_not_even hr (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos (by omega : 0<s) hx)))
  rw [Nat.mul_assoc (Q ..),quot,Nat.mul_right_comm (Q ..),quot,
    Nat.mul_assoc (a (d-1)),quot,Nat.mul_left_comm p 2,Nat.mul_left_comm p 2]
  let k := 2*((p+1)/4)+1
  have h₁ : 0<k ∧ ¬2∣k ∧ k≤p ∧ p≤2*k ∧ 2*k<s := by unfold k;omega
  have h₂ : p*r≤(r-1)*s := by
    have hu := Nat.mul_le_mul_left (r-1) (by omega : p+1≤s)
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.mul_comm r p] at hu
    omega
  exact h.span_double_pair (by omega) hx hi hj ho h₁.1 h₁.2.1 h₁.2.2.1
    h₁.2.2.2.2 (by rw [Nat.mul_comm];exact h₁.2.2.2.1) (Nat.mul_le_mul_left _ h₂) hd hn

theorem Prior.joint_orbit_pair (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hl : 5≤p) (hi : p<r) (hj : r<s)
    (hx : 0<x) (hd : d=p*(r*(s*x))) (hn : d≤n) :
    8*(Q p (2*(s*x))*Q p (2*(r*x))*a (2*(r*(s*x))))≤a (d-1)^2 := by
  have ho := odd_prime_not_even hr (by omega)
  have hp' := odd_prime_not_even hp (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have h₁ := h.joint_orbit_width hr hl hi hj (by omega) hx hd hn
  have hr₀ := Nat.mul_pos (by omega : 0<r) hx
  have hs₀ := Nat.mul_pos (by omega : 0<s) hx
  have hr' := Nat.le_mul_of_pos_right r hx
  have hw := Nat.mul_pos (by omega : 0<r) hs₀
  have hw' := Nat.mul_le_mul_right (r*(s*x)) hl
  rw [←hd] at hw'
  have h₂ := h.origin_join (by decide : 0<2) (by omega : 1<2*(s*x)) (by omega : 0<r)
    (.inr ho) (by rw [Nat.mul_left_comm r 2] : 2*(r*(s*x))≤r*(2*(s*x)))
    (by rw [Nat.mul_left_comm r 2];omega : 2*(r*(2*(s*x)))≤d-1) (by omega)
  have h₃ := le_trans (by decide : 8≤a 10) (term_mono (by omega : 10≤2*(r*x)))
  apply le_trans (Nat.mul_le_mul_right _ h₃)
  rw [Nat.pow_two]
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_right (a (2*(r*(s*x)))) h₁)
    (le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₂)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_width
#print axioms A211384Rounding.Prior.joint_orbit_pair
