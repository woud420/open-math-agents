import A211384Track22ActualNeighborOrder

/-!
# A variable bound for common divisors from the tripling interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_gap (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    a (3*z-2)-a (3*z-3)+1 ≤ 2*Q 2 z-a (z-1) ∧
    2*Q 2 z-a (z-1) ≤ Q 2 z-6 := by
  have hh := (h.six_minimal_rise hp hz hu hf).2.1
  have hi := strict_index (show 3*z-2 < 3*z-1 by omega)
  have hx := strict_index (show 3*z-3 < 3*z-2 by omega)
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  omega

theorem FirstTilt.odd_adaptive (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hc : ¬ (3*z-2).Prime)
    (hg : Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) * (2*Q 2 z-a (z-1)-1) ≤ 2*Q 2 z-3)
    (hd : Q 3 (2*z-1) ∣ a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) :
    Earlier n := by
  have hn := h.six_eq
  apply neighbor_residue_left (show 2*(3*z-2) ≤ 3*(2*z-1) by omega)
    (by omega) (by omega) hc (by decide) (by omega)
  · rwa [show 3*(2*z-1)=n-3 by omega,show 2*(3*z-2)=n-4 by omega,
      show 3*z-2-1=3*z-3 by omega]
  rw [show 3*z-2-1=3*z-3 by omega]
  have hh := (h.odd_gap hp hz hu hf).1
  have hv := (h.odd_lower hp hz hu hf).1
  have hm := Nat.gcd_pos_of_pos_left (Q 2 (3*z-2))
    (q_pos (by decide : 0<3) (by omega : 0 < 2*z-1))
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [residual_mul,Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (by omega : a (3*z-2)-a (3*z-3) ≤
      2*Q 2 z-a (z-1)-1)).trans (hg.trans hv)

theorem FirstTilt.odd_ten (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hs : 2*s = 3*z-1) (hi : s.Prime) (hz' : 225 ≤ z)
    (hc : ¬ (3*z-2).Prime) (hg : Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) ≤ 10)
    (hd : Q 3 (2*z-1) ∣ a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) :
    Earlier n := by
  have hj := prime_step (prime_iff.mpr hi) (by omega : 3 ≤ s)
  have hy := (h.half_unit_bound hp hz hu hf hs hj).2 hz'
  have hv := Nat.mul_le_mul_right (2*Q 2 z-a (z-1)-1) hg
  exact h.odd_adaptive hp hz hu hf hc (by omega) hd

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_gap
#print axioms A211384Rounding.LastFall.FirstTilt.odd_adaptive
#print axioms A211384Rounding.LastFall.FirstTilt.odd_ten
