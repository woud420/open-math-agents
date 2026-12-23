import A211384Track22RecoverGateReach

/-!
# Testing the entire route at a first failure or a maximal prime comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.front_route (h : FirstTilt n z (2*z) y) (hy : 3*x ≤ y)
    (hx : z < x) (ht : 3*z ≤ x+w) (hu : x+w < y)
    (hr : route n 2 x (Q 2 y) w < Q 2 z) : Earlier n := by
  have hz := h.base
  have hn := h.floor
  exact route_force (by decide) (by omega) (h.binary_after hx hy).1
    (h.binary_pre hz ht (by omega)) hr

theorem FirstTilt.front_row (h : FirstTilt n z x (3*z)) (hx : 2*y ≤ x)
    (hy : z < y) (ht : 2*z ≤ y+w) (hu : y+w < x)
    (hr : route n 3 y (Q 3 x) w < Q 3 z) : Earlier n := by
  have hz := h.base
  have hn := h.floor
  exact route_force (by decide) (by omega) (h.ternary_after hy hx).1
    (h.ternary_pre hz ht (by omega)) hr

theorem route_at_peak (h : Peak p q z) (hx : 3 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z) (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧ z ∣ x+w ∧ Q p z ≤ route (p*q*z) p x b w := by
  have hp := h.pair.left.large
  obtain ⟨w,hw,ht,hd,hg,_⟩ := repayment h (by omega) hy (hl.trans_lt hb) he
  exact ⟨w,hw,ht,hd,hg.trans (route_le hp hx hl he w)⟩

theorem route_at_divisor (h : Peak p q z) (hw : Widest p q z) (ho : p ≠ 2 ∨ ¬2 ∣ d)
    (hd : z=x*d) (hx : 1 < d) (hq : 2*d ≤ q)
    (hr : ∀ w, 0 < w → w < 2*z → z ∣ q*x+w →
      route (p*q*z) p (q*x) (Q p z-1) w < Q p z) :
    Earlier (p*q*z) := by
  have hz := h.base
  have hv := Nat.mul_le_mul_right x hq
  rw [Nat.mul_assoc,Nat.mul_comm d x,←hd] at hv
  have hh := Nat.mul_le_mul_left (q*x) (by omega : 2 ≤ d)
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,←hd] at hh
  have hl := short_delete h hw ho (by omega : d < q) hd
  by_contra he
  obtain ⟨w,hm,ht,hs,hg⟩ := route_at_peak h (by omega : 3 ≤ q*x) (by omega)
    (by omega : Q p (q*x) ≤ Q p z-1) (by omega) he
  exact (hr w hm ht hs).not_ge hg

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.front_route
#print axioms A211384Rounding.LastFall.FirstTilt.front_row
#print axioms A211384Rounding.LastFall.route_at_peak
#print axioms A211384Rounding.LastFall.route_at_divisor
