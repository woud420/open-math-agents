import A211384Track22ActualNeighborDrop

/-!
# Testing the exceptional ratio using the quotient gap alone
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem gcd_double_gap (he : u ≠ 2*v) (hl : u ≤ 2*v+k) (hu : 2*v ≤ u+k) :
    Nat.gcd u v ≤ k := by
  have hv := Nat.gcd_dvd_left u v
  have hw := (Nat.gcd_dvd_right u v).trans (Nat.dvd_mul_left v 2)
  rcases lt_or_gt_of_ne he with ht|ht
  · have := Nat.le_of_dvd (show 0 < 2*v-u by omega) (Nat.dvd_sub hw hv)
    omega
  have := Nat.le_of_dvd (show 0 < u-2*v by omega) (Nat.dvd_sub hv hw)
  omega

theorem FirstTilt.odd_near (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hl : Q 2 z ≤ Q 2 (3*z-2)+3)
    (he : Q 3 (2*z-1) ≠ 2*Q 2 (3*z-2)) :
    Nat.gcd (Q 3 (2*z-1)) (Q 2 (3*z-2)) ≤ 10 := by
  have ht := h.odd_lower hp hz hu hf
  have hh := h.odd_upper hp hz hu hf
  have hv := (h.six_pre_chain hp hz hu hf).2.2
  exact gcd_double_gap he (by omega) (by omega)

theorem FirstTilt.odd_near_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hs : 2*s = 3*z-1) (hi : s.Prime) (hz' : 225 ≤ z)
    (hc : ¬ (3*z-2).Prime) (hl : Q 2 z ≤ Q 2 (3*z-2)+3)
    (he : Q 3 (2*z-1) ≠ 2*Q 2 (3*z-2))
    (hd : Q 3 (2*z-1) ∣ a (n-3)-a (n-4)+Q 2 (3*z-2)*(a (3*z-3)+1)) :
    Earlier n :=
  h.odd_ten hp hz hu hf hs hi hz' hc (h.odd_near hp hz hu hf hl he) hd

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gcd_double_gap
#print axioms A211384Rounding.LastFall.FirstTilt.odd_near
#print axioms A211384Rounding.LastFall.FirstTilt.odd_near_descent
