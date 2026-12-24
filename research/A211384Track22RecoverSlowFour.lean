import A211384Track22RecoverSlowReturn

/-!
# The short intervals ending at two or four times an earlier index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_tilt (h : FirstTie n z (2*z) y)
    (hd : Q 2 y < Q 2 z) : FirstTilt n z (2*z) y := by
  have hn := h.binary.1
  have hz := h.base
  have hy := h.right
  apply h.strict
  rw [hn,←quot 2 y,←quot 2 z,Nat.mul_right_comm (Q 2 y)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hd
    (positive (by omega))) (positive (by omega))

theorem FirstTie.slow_four (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) :
    2*a (3*q/2) < a (4*z) ∧ 3*q < 8*z ∧
      Burst (3*q/2) (4*z) ∧ Burst z (2*((2*z+2)/3)) := by
  have hn := h.binary.1
  have hh := h.slow_tilt hd
  have hm := (h.slow_side hp (by omega) hu hd).2
  have hv := h.slow_base hp (by omega) (by omega) hd
  have hr := hh.by_two (by omega : 150 ≤ 2*z) (by omega)
  rw [show 2*(2*z)=4*z by omega] at hr
  have hy := hh.by_two (by omega : 150 ≤ (2*z+2)/3) (by omega)
  have hf := hh.front_eight hp (by omega)
  exact ⟨by omega,hf,hh.burst (by omega) (by omega) (by omega) (by omega) (by omega),
    hh.burst (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_tilt
#print axioms A211384Rounding.LastFall.FirstTie.slow_four
