import A211384Track22FiniteSpanFifteen

/-!
# The three odd deletions at an even modulus with largest prime at least eleven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_odd (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht' : IsPrime t)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (ht : 11≤t) (hx : 0<x)
    (he : 5*(2*(r*(s*(t*x))))≤6*v) (hn : v<n) (hw : 2869≤2*(r*(s*(t*x)))) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*(2*(r*(s*(t*x))))≤a v := by
  by_cases hv : 2*r≤s ∨ 11≤r
  · obtain ⟨k,m,hk⟩ := small_lane_odd hl hi hv ht
    have hh := h.small_lane_start (by omega : 3≤t) hl (by omega : 1<s) hx hn
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he) hk
      (Nat.le_trans hw (Nat.le_of_eq (by ac_rfl))) (.inr hj)
    simp only [Nat.mul_left_comm t s, Nat.mul_left_comm t r] at hh
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh
  have hp := lane_small_prime hs (by omega)
  have hq : r=3 ∨ r=5 ∨ r=7 := by
    by_cases hh : r=3
    · exact .inl hh
    have := lane_small_prime hr (by omega)
    omega
  rcases hq with rfl|rfl|rfl
  · have ha : s=5 := by omega
    subst s
    have hb := Nat.le_mul_of_pos_right t hx
    have hu := h.span_fifteen ht hx (by omega) (by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc,show 3*(5*x)=15*x by omega,
      show 2*(3*(5*(t*x)))=30*(t*x) by omega]
    have hv := h.product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<4*(t*x)) (.inr (by decide)) (by omega)
    have hc := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 2*(3*(t*x))≤2*(4*(t*x))))
      (term_mono (by omega : 2*(5*(t*x))≤3*(4*(t*x)))))
      (Nat.le_trans hv (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*(t*x)))≤v))
        (term_mono (by omega : 4*(t*x)≤5*(t*x)))))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
    rw [quot]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*(t*x)))
    rw [Nat.mul_comm (Q ..),Nat.mul_assoc,quot]
    exact hc
  · have ha : s=7 := by omega
    subst s
    exact h.small_five_seven ht hx he hn hw
  obtain ⟨k,hk⟩ := small_lane_seven (by omega : 11≤s)
    (by have := lane_small_prime ht' (by omega);omega : 13≤t)
  have hh := h.small_lane_start (by decide : 3≤7) (by omega : 3≤t) (by omega : 1<s) hx hn
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he) hk
    (Nat.le_trans hw (Nat.le_of_eq (by ac_rfl))) (.inl hj)
  rw [Nat.mul_left_comm t s] at hh
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.span_odd
