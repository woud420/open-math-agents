import A211384Track22ActualSixHalfCarry

/-!
# A divisor test involving only the two doubling quotients at smaller bases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_lower_ratio (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hr : 2*r=z-1) :
    Q 2 r ≤ Q 2 (s-1) ∧
    Q 2 (s-1)*Q 3 r = Q 2 r*(2*Q 2 z-3) ∧ 6*Q 2 r < Q 3 r := by
  have ht : s-1 = 3*r := by omega
  have hn := h.six_eq
  have hx := switch_products 2 3 r (by omega)
  have hv := (h.six_extra hp hz hu).2.1
  rw [←ht,hr,show Q 3 (z-1)=2*Q 2 z-3 by omega,Nat.mul_comm _ (Q 2 r)] at hx
  refine ⟨h.binary_pre (by omega) (by omega) (by omega),hx,?_⟩
  have hl := (h.half_large hp hz hu hs).1
  have hd := term_mono (Nat.sub_le z 1)
  apply Nat.lt_of_mul_lt_mul_right (a:=a r)
  rw [Nat.mul_assoc,quot,quot,hr,←ht]
  omega

theorem FirstTilt.half_flat_divisor (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hr : 2*r=z-1) (he : Q 2 s=Q 2 (s-1)) :
    Q 2 (s-1) ∣ Q 2 r*(a (z-1)-3) ∧
      residual (Q 2 (s-1)) (Q 2 r) ∣ a (z-1)-3 := by
  have ht := (h.half_lower_ratio hp hz hu hf hs hr).2.1
  have hh := (h.six_half_span hp hz hu hf hs).1
  have hy := h.six_minimal_band hp hz hu hf
  have hw := flat_width he.symm
  change stepTwo s = _ at hw
  have hd : Q 2 (s-1) ∣ stepTwo s := ⟨_,by rw [hw,he]⟩
  have ha : Q 2 (s-1) ∣ Q 2 r*(a (z-1)-3) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_trans hd (Nat.dvd_mul_left _ (Q 2 r)))).mpr
    rw [←Nat.mul_add,show stepTwo s+(a (z-1)-3)=2*Q 2 z-3 by omega,←ht]
    exact Nat.dvd_mul_right ..
  exact ⟨ha,(residual_spec (q_pos (by decide : 0 < 2) (by omega : 0 < s-1))).mpr
    (by rwa [Nat.mul_comm])⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_lower_ratio
#print axioms A211384Rounding.LastFall.FirstTilt.half_flat_divisor
