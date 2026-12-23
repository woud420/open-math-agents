import A211384Track22ActualSixHalfLast

/-!
# A two-value range at the preceding odd index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_previous (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) :
    a (n-3) = Q 2 z * (a (3*z-3)+a (z-1)+2) ∧
    (Q 2 (3*z-2)+1=Q 2 z ∨ Q 2 (3*z-2)=Q 2 z) := by
  have hn := h.six_eq
  obtain ⟨hb,hh⟩ := h.half_pair hp hz hu hf hs hi hj
  have hw := (h.six_minimal_rise hp hz hu hf).2.1
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  have hu' := h.six_binary_bound hz
  have ht := h.six_pre_chain hp hz hu hf
  have hm := term_mono (show 3*z-3 ≤ 3*z-1 by omega)
  rw [show a (3*z-1)+2*(a z-Q 2 z)=a (3*z-3)+a (z-1)+2 by omega] at hh
  refine ⟨hh,?_⟩
  suffices Q 2 (3*z-2) ≤ Q 2 z by omega
  by_contra! hk
  have hl := strict_index (show 2*(3*z-2) < n-3 by omega)
  rw [←quot 2 (3*z-2),hh,Nat.mul_add,Nat.mul_add,Nat.mul_comm (Q 2 z) 2] at hl
  have he := Nat.mul_le_mul (show Q 2 z+1 ≤ Q 2 (3*z-2) by omega)
    (term_mono (show 3*z-3 ≤ 3*z-2 by omega))
  rw [Nat.add_mul,Nat.one_mul] at he
  have hv := (h.six_extra hp hz hu).2.1
  have hc := Nat.mul_le_mul_right (a (z-1)) (show Q 2 z+2 ≤ Q 3 (z-1) by omega)
  rw [Nat.add_mul,quot,show 3*(z-1)=3*z-3 by omega] at hc
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_previous
