import A211384Track22FiniteGreedyOriginMultiple
import A211384Track22FiniteCornerFour

/-!
# Remove the surviving part of the final multiplier from the four-comparison cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_paid_same (hd : u∣s) :
    residual u (Nat.gcd s m)=residual u m := by
  rw [residual,residual,←Nat.gcd_assoc,Nat.gcd_eq_left hd]

theorem origin_paid_both (hu : 0<u) (hd : u∣s) :
    residual u (v*Nat.gcd s m)=residual u (v*m) := by
  rw [residual_cancel hu,residual_cancel hu,
    origin_paid_same (Nat.dvd_trans (residual_dvd ..) hd)]

def originFourFee (z b u : Nat) := 2^(10*b*(2*z.log2-1))*(u*u)

theorem Peak.origin_four (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : originFourFee z b u<lossDiv p q z) :
    CornerFour p q z b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') h.origin_paid.1
  have hh := Nat.mul_lt_mul_of_pos_right ht h.origin_paid.1
  rw [h.origin_paid.2.2,originFourFee,Nat.mul_assoc] at hh
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,t,k,hi,hj,he,hk,hw,hd,hl,h₁,h₂,_⟩ := corner_live hp hq (by omega) ha hc hb hv
    (tie_totient_ratio hz') (by decide : 0<1) (by rw [Nat.one_mul];exact hh)
  have hh' := corner_raw_need hp' hq' hz' hi hj
  have h₃ := requirement_pos hp' hq' hz'
  rw [cornerKept,cornerAfter,originPaid,origin_paid_both (Nat.pos_of_dvd_of_pos hh' h₃) hh'] at hd
  obtain ⟨hy,hg⟩ := corner_settled hp' hq' hz' hi hj hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel h₃,h.origin_paid.2.1] at hl
  exact ⟨i,j,t,k,he,hk,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),hy,
    (hi.sep hj hy).2.2,hg⟩

end A211384Rounding
#print axioms A211384Rounding.origin_paid_same
#print axioms A211384Rounding.origin_paid_both
#print axioms A211384Rounding.Peak.origin_four
