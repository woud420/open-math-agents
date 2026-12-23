import A211384Track22ActualNeighborRise

/-!
# The necessary congruence is sufficient for small common divisors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.odd_spaced (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hg : Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) ≤ 2) :
    a (3*z-2)-a (3*z-3) ≤ residual (Q 3 (2*z-1)) (Q 2 (3*z-2)) := by
  have hh := h.odd_lower hp hz hu hf
  have ht := Nat.mul_le_mul_left (residual (Q 3 (2*z-1)) (Q 2 (3*z-2))) hg
  rw [residual_mul,Nat.mul_comm _ 2] at ht
  omega

theorem FirstTilt.odd_divisor (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hg : Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) ≤ 2)
    (hc : ¬ (3*z-2).Prime)
    (hd : Q 3 (2*z-1) ∣ a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) :
    Earlier n := by
  have hn := h.six_eq
  apply neighbor_residue_left (show 2*(3*z-2) ≤ 3*(2*z-1) by omega)
    (by omega) (by omega) hc (by decide) (by omega)
  · rwa [show 3*(2*z-1)=n-3 by omega,show 2*(3*z-2)=n-4 by omega,
      show 3*z-2-1=3*z-3 by omega]
  rw [show 3*z-2-1=3*z-3 by omega]
  exact h.odd_spaced hp hz hu hf hg

theorem FirstTilt.odd_iff (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hg : Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) ≤ 2) :
    a (3*z-2)=a (3*z-3)+1 ↔
      Q 3 (2*z-1) ∣ a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1) := by
  have hn := h.six_eq
  have hh := term_mono (show n-4 ≤ n-3 by omega)
  have ha : Q 3 (2*z-1) ∣ a (n-3) := by
    rw [show n-3=3*(2*z-1) by omega, ←quot];exact Nat.dvd_mul_right ..
  constructor
  · intro hj
    rwa [← hj,quot,show 2*(3*z-2)=n-4 by omega,Nat.sub_add_cancel hh]
  intro hd
  have hx := Nat.dvd_sub ha hd
  rw [show a (n-3)-(a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) =
    a (n-4)-Q 2 (3*z-2)*(a (3*z-3)+1) by omega,show n-4=2*(3*z-2) by omega,
    ←quot 2 (3*z-2),←Nat.mul_sub,Nat.mul_comm (Q 2 (3*z-2))] at hx
  have ht := (residual_spec (q_pos (by decide : 0 < 3) (by omega : 0 < 2*z-1))).mpr hx
  have hl := h.odd_spaced hp hz hu hf hg
  have he := gap (by omega : 3*z-3 ≤ 3*z-2)
  by_contra! hw
  have := Nat.le_of_dvd (by omega : 0 < a (3*z-2)-(a (3*z-3)+1)) ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_spaced
#print axioms A211384Rounding.LastFall.FirstTilt.odd_divisor
#print axioms A211384Rounding.LastFall.FirstTilt.odd_iff
