import A211384Track22FiniteJointLossOrbitShift

/-!
# Bounding the largest prime by four times the square of the least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_bound (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 5≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u)
    (hv : u<v) (he : p*t≤v ∨ 4*p^2≤v)
    (heq : d=p*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) :
    8*(SpanDoubleCost p (r*(s*(t*(u*(v*x))))) (s*(t*(u*(v*x))))
      (r*(t*(u*(v*x)))) (r*(s*(u*(v*x)))) (r*(s*(t*(v*x))))*
      Q p (2*(r*(s*(t*(u*x))))))≤a (d-1)^3 := by
  by_cases hh : p*t≤v
  · exact h.joint_orbit_far hp hr hs ht hu hx (by omega) hi hj hk hu' hv hh heq hn
  have h₁ := he.resolve_left hh
  have h₃ : 4*p<t := Nat.lt_of_mul_lt_mul_left (a:=p) (by
    rw [Nat.mul_left_comm,←Nat.pow_two]
    omega)
  let m := t/(2*p)
  have h₄ : 2*(p*m)<t := by
    have ha := Nat.mul_div_le t (2*p)
    rw [Nat.mul_assoc] at ha
    have ho := odd_prime_not_even ht (by omega)
    unfold m;omega
  have h₅ : t<2*(p*m)+2*p := by
    have := Nat.lt_mul_div_succ t (by omega : 0<2*p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at this
    unfold m;omega
  have h₆ : 0<m := Nat.div_pos (by omega) (by omega)
  have h₇ : p*t≤m*v := by
    have ht' : t≤4*(p*m) := by omega
    exact le_trans (Nat.mul_le_mul_left p ht') (le_trans
      (le_of_eq (by rw [Nat.pow_two];ac_rfl)) (Nat.mul_le_mul_left m h₁))
  have h₈ := h.joint_orbit_pair hp hr hs hl hi hj
    (by repeat' first | apply Nat.mul_pos | omega : 0<t*(u*(v*x))) heq hn
  have h₉ := h.joint_orbit_three hp hu hl (by omega) hu'
    (by repeat' first | apply Nat.mul_pos | omega : 0<r*(s*x))
    (by rw [heq];ac_rfl) hn h₆ h₄ h₇
  unfold SpanDoubleCost
  rw [Nat.pow_succ]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₈ h₉)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_bound
