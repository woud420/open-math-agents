import A211384Track22ActualNeighborDescent

/-!
# The two odd indices at the boundary without any primality hypotheses on the neighbors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_lower (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    2*Q 2 z-3 ≤ Q 3 (2*z-1) ∧
    (Q 2 z-3)*a z ≤ a (2*z-1) ∧
    a (3*z-2)-a (3*z-3) < Q 2 z-6 := by
  have ht := (h.six_before (by omega : 1 < z-1) (by omega)).2.2
  have hv := (h.six_extra hp hz hu).2.1
  have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg := step_le (show 3 ≤ 2*z by omega)
  have hh := (h.six_minimal_rise hp hz hu hf).2.1
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  have hi := strict_index (show 3*z-2 < 3*z-1 by omega)
  have hx := strict_index (show 3*z-3 < 3*z-2 by omega)
  rw [Nat.sub_mul (Q 2 z),quot]
  omega

theorem FirstTilt.odd_upper (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    Q 3 (2*z-1) ≤ 2*Q 2 z+4 := by
  have hx := (h.odd_lower hp hz hu hf).2.1
  have hv := (h.six_extra hp hz hu).2.1
  have hw := h.six_binary_bound hz
  have hb := h.six_options hp hu.le
  have hl := strict_index (by omega : 3*(2*z-1)<3*(2*z))
  rw [←quot 3 (2*z-1),←quot 3 (2*z),←quot 2 z,←Nat.mul_assoc _ (Q 2 z)] at hl
  have hh := Nat.mul_le_mul_left (Q 3 (2*z-1)) hx
  rw [←Nat.mul_assoc] at hh
  have he := Nat.lt_of_mul_lt_mul_right (hh.trans_lt hl)
  by_contra! hg
  have hd := Nat.mul_le_mul_right (Q 2 z-3) (show 2*Q 2 z+5 ≤ Q 3 (2*z-1) by omega)
  rw [Nat.add_mul,Nat.mul_sub,Nat.mul_assoc 2,Nat.mul_comm _ 3] at hd
  rw [show Q 3 (2*z) = 2*Q 2 z-2 by omega,Nat.sub_mul,Nat.mul_assoc 2] at he
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_lower
#print axioms A211384Rounding.LastFall.FirstTilt.odd_upper
