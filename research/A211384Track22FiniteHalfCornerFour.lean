import A211384Track22FiniteHalfLoss
import A211384Track22FiniteCornerFour

/-!
# Four denominators when an inexact near halving passes a one-sided test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.half_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hy : a z≤8*(a (z-1)-1)) (he : Q p z≠2*Q p (q*z))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : 4*(2^(10*b*(2*z.log2-1))*(u*u*multiplier (p*q*z)))≤a (z-1)) :
    CornerFour p q z b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz')
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  have hr := (h.near_half hz hs hf).resolve_right (Nat.not_lt_of_ge hy)
  have ht' := hr.price (b:=3) (by have := step_base_size (by omega : 26≤z);omega) he
  rw [need_greedy hp' hq' hz'] at ht'
  have hd := Nat.le_of_dvd (requirement_pos hp' hq' hz')
    (residual_dvd (requirement p q z) (multiplier (p*q*z)))
  have hh : 2^(10*b*(2*z.log2-1))*(u*u*multiplier (p*q*z))<requirement p q z := by
    have := step_base_size (by omega : 26≤z)
    omega
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,t,k,hi,hj,he,hk,hw,hd,hl,h₁,h₂,_⟩ := corner_live hp hq (by omega) ha hc hb hv
    (tie_totient_ratio hz') (by decide : 0<1) (by rw [Nat.one_mul];exact hh)
  obtain ⟨hy,hg⟩ := corner_settled hp' hq' hz' hi hj hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp' hq' hz'),
    ←need_greedy hp' hq' hz'] at hl
  exact ⟨i,j,t,k,he,hk,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),hy,(hi.sep hj hy).2.2,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.half_four
