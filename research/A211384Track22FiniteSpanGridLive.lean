import A211384Track22FiniteSpanGridTau
import A211384Track22FiniteCornerFour

/-!
# A shared surviving power with both cofactors bounded by the divisor count
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b i j : Nat}

def SpanCornerLive (p q z m b r c : Nat) :=
  ∃ i j t k, SpanCornerPoint p z i ∧ SpanCornerPoint q z j ∧ IsPrime t ∧ 0<k ∧ b<t^k ∧
    t^k∣cornerKept p q z m i j ∧ t^k∣residual (requirement p q z) m ∧
    CornerSupply p z b (t^k) i ∧ CornerSupply q z b (t^k) j ∧
    c<cornerDiscount p q z (m*(spanReserve p z 8*spanReserve q z 8)) (Nat.lcmUpto b) (i,j)^cornerCost r z i j

theorem span_corner_kept (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (ht : d∣cornerKept p q z (m*u) i j) (hd : 1<d) :
    d∣cornerKept p q z m i j ∧ ¬cornerRaw p q z i j∣u := by
  have hu := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  have hv := Nat.dvd_trans ht (Nat.gcd_dvd_left ..)
  rw [cornerAfter] at hv
  refine ⟨Nat.dvd_gcd ?_ (Nat.dvd_trans ht (Nat.gcd_dvd_right ..)),?_⟩
  · rw [residual_cancel hu] at hv
    exact Nat.dvd_trans hv (residual_dvd ..)
  intro hh
  apply Nat.ne_of_gt hd
  exact Nat.eq_one_of_dvd_one (Nat.dvd_trans hv ((residual_spec hu).mpr
    (by rw [Nat.one_mul];exact Nat.dvd_trans hh (Nat.dvd_mul_left ..))))

theorem Peak.span_corner_live (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : (cornerFee b z*m)^4≤a (z-1)) (hm : 0<m) (hb : 3≤b)
    (hr : z≤r*z.totient) :
    SpanCornerLive p q z m b r (Nat.sqrt (a (z-1))) := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hv : 0<spanReserve p z 8*spanReserve q z 8 :=
    Nat.mul_pos (span_reserve_pos hp' hz' _) (span_reserve_pos hq' hz' _)
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hy := step_base_size (by omega : 26≤z)
  have h₀ := h.high_slot (by omega) hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hi := h.before.span_reserve_strict hp (by omega : 1<z) (corner_four_lift h₀.2.1 _) hn 8
  have hj := h.before.span_reserve_strict hq (by omega : 1<z) (corner_four_lift h₀.2.1 _) hn 8
  rw [cornerFee,Nat.mul_assoc] at ht
  have h₁ := corner_root_spend ht hi hj
  have h₂ : 2*(2^(10*b*(2*z.log2-1))*(Nat.sqrt (a (z-1))*
      (m*(spanReserve p z 8*spanReserve q z 8))))≤a (z-1) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₁
  obtain ⟨i,j,t,k,hi',hj',he,hk,hw,hd,hl,h₃,h₄,h₅⟩ := corner_live hp hq (by omega)
    ha hc hb (Nat.mul_pos hm hv) hr (Nat.sqrt_pos.mpr (by omega : 0<a (z-1)))
    (Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h₂ hh))
      (corner_slot_limit hp.large hq.large hz'))
  obtain ⟨hu,hh'⟩ := span_corner_kept hp' hq' hz' hi' hj' hd (by omega)
  obtain ⟨h₆,h₇⟩ := corner_rest_independent hp.large hq.large hz' hi' hj' hh'
  exact ⟨i,j,t,k,span_corner_point hp (by omega) h₆,span_corner_point hq (by omega) h₇,
    he,hk,hw,hu,(corner_kept_survives hp' hq' hz' hi' hj' hu).1,h₃,h₄,h₅⟩

end A211384Rounding
#print axioms A211384Rounding.span_corner_kept
#print axioms A211384Rounding.Peak.span_corner_live
