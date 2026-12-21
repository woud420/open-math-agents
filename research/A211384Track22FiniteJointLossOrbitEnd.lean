import A211384Track22FiniteJointLossOrbitSmall

/-!
# The two kinds of room needed for five paired charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointOrbitRoom (p : Nat) := if p<19 then 1 else 2

theorem Prior.joint_orbit_end (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (_ht : IsPrime t) (hl : 5≤p)
    (hi : p<r) (hj : r<t) (ht' : p+6≤t)
    (ha : p<19 → 2*p+3≤t)
    (hx : 0<x) (hd : d=p*(r*(t*x))) (hn : d≤n) :
    Q p (2*(t*x))*Q p (2*(r*x))*a (2*(r*x)) ≤
      a (d-1)*Q (jointOrbitRoom p) (2*(t*x)) := by
  unfold jointOrbitRoom
  split
  · next hb =>
    have ho := odd_prime_not_even hr (by omega)
    have hu := odd_prime_not_even hp (by omega)
    apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by decide : 0<2)
      (Nat.mul_pos (by omega : 0<t) hx)))
    rw [Nat.mul_assoc (Q ..),quot,Nat.mul_right_comm (Q ..),quot,
      Nat.mul_assoc (a (d-1)),quot,Nat.mul_left_comm p 2,Nat.mul_left_comm p 2]
    have hh := ha hb
    have h₁ : 2*(p*r)≤(r-1)*t := by
      have h₂ := Nat.mul_le_mul_left (r-1) hh
      rw [Nat.mul_add,Nat.mul_comm _ 3,Nat.mul_left_comm _ 2,Nat.sub_mul,Nat.one_mul,Nat.mul_comm r p] at h₂
      omega
    exact h.span_double_pair (by omega) hx hi hj ho (by omega : 0<p) hu (Nat.le_refl _)
      (by omega) (by rw [Nat.mul_one]) (by rwa [Nat.one_mul]) hd hn
  exact h.joint_orbit_width hr hl hi hj (by omega) hx hd hn

theorem Prior.joint_orbit_mid (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (ht : IsPrime t) (hl : 5≤p)
    (hi : p<r) (hj : r<t) (ht' : p+6≤t) (hf : p=5 → 13≤t) (hg : p=7 → 17≤t)
    (hx : 0<x) (hd : d=p*(r*(t*x))) (hn : d≤n) :
    Q p (2*(t*x))*Q p (2*(r*x))*a (2*(r*x)) ≤
      a (d-1)*Q (spanRoom p) (2*(t*x)) :=
  h.span_double_room hp hr ht (by omega) hi hj ht' (by omega) hf hg hx hd hn

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_end
#print axioms A211384Rounding.Prior.joint_orbit_mid
