import A211384Track22FiniteJointLossOrbitCost

/-!
# Retaining a term for the last prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_spare (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u)
    (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n) :
    (a (2*(r*(s*(u*x))))*a (2*(r*(s*(t*x)))))*SpanDoubleCost p (r*(s*(t*(u*x))))
      (s*(t*(u*x))) (r*(t*(u*x))) (r*(s*(u*x))) (r*(s*(t*x)))≤a (d-1)^3 := by
  have hp' := odd_prime_not_even hp hl
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have ht' := odd_prime_not_even ht (by omega)
  have ho := lane_small_prime hr (by omega)
  have ho' := lane_small_prime hs (by omega)
  have ho'' := lane_small_prime ht (by omega)
  have ha : p+6≤t ∧ 11≤t ∧ (p=5 → 13≤t) ∧ (p=7 → 17≤t) := by omega
  have hv := Nat.mul_pos (by omega : 0<u) hx
  have hw := Nat.mul_pos (by omega : 0<t) hx
  have h₁ := h.span_double_room hp hr ht hl hi (by omega) ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2 (Nat.mul_pos (by omega : 0<s) hv)
    (by rw [heq,Nat.mul_left_comm t s]) hn
  have h₂ := h.span_double_room hp hs hu hl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Nat.mul_pos (by omega : 0<r) hw)
    (by rw [heq];ac_rfl) hn
  have h₃ := h.span_double_remains hl hr' hi hj (Nat.mul_pos (by omega : 0<t) hv) heq hn

  rw [Nat.mul_left_comm t s] at h₁
  rw [Nat.mul_left_comm u r,Nat.mul_left_comm u t,Nat.mul_left_comm s r] at h₂
  unfold SpanDoubleCost
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right (a (2*(r*(s*(t*(u*x)))))) (Nat.mul_le_mul h₁ h₂))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₃)))

theorem Prior.joint_orbit_far (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u)
    (hv : u<v) (he : p*t≤v)
    (heq : d=p*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) :
    8*(SpanDoubleCost p (r*(s*(t*(u*(v*x))))) (s*(t*(u*(v*x))))
      (r*(t*(u*(v*x)))) (r*(s*(u*(v*x)))) (r*(s*(t*(v*x))))*
      Q p (2*(r*(s*(t*(u*x))))))≤a (d-1)^3 := by
  have h₀ := h.joint_orbit_spare hp hr hs ht hu (Nat.mul_pos (by omega : 0<v) hx) hl
    hi hj hk hu' heq hn
  have h₁ := Nat.mul_le_mul_right (r*(s*(u*x))) he
  have h₂ : p*(2*(r*(s*(t*(u*x)))))≤2*(r*(s*(u*(v*x)))) := by
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_left 2 h₁) (le_of_eq (by ac_rfl)))
  have h₃ := Nat.mul_pos (by omega : 0<v) hx
  have hr₀ := odd_prime_not_even hr (by omega)
  have h₄ := Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) h₃))
  have h₅ := le_trans (by decide : 8≤a 10) (term_mono (by omega : 10≤2*(r*(s*(t*(v*x))))))
  have h₆ := le_trans (Nat.le_mul_of_pos_right (Q p (2*(r*(s*(t*(u*x))))))
    (positive (by repeat' first | apply Nat.mul_pos | omega)))
    (le_trans (quot ..).le (term_mono h₂))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₆ h₅)) h₀)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_spare
#print axioms A211384Rounding.Prior.joint_orbit_far
