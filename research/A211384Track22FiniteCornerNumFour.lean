import A211384Track22FiniteCornerNumExact
import A211384Track22FiniteCornerFour

/-!
# One earlier numerator forces four shared denominators for any slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.num_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : 2^(10*b*(2*z.log2-1))*(u*u)≤cornerNum p q z) :
    CornerFour p q z b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz')
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) h.corner_num_lower
  rw [Nat.mul_comm (multiplier _),Nat.mul_assoc] at hh
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,t,k,hi,hj,he,hk,hw,hd,hl,h₁,h₂,_⟩ := corner_live hp hq (by omega) ha hc hb hv
    (tie_totient_ratio hz') (by decide : 0<1) (by rw [Nat.one_mul];exact hh)
  obtain ⟨hy,hg⟩ := corner_settled hp' hq' hz' hi hj hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp' hq' hz'),
    ←need_greedy hp' hq' hz'] at hl
  exact ⟨i,j,t,k,he,hk,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),hy,(hi.sep hj hy).2.2,hg⟩

theorem Peak.cut_four_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b) (hw : CornerIndex z w)
    (ht : 2^(10*b*(2*z.log2-1))*(u*u)≤cutNum p q z w)
    (hn : ¬CornerFour p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  exact h.test_descent (by omega) hc (fun hf=> hn (h.num_four hz hs hf hu hu' hb
    (Nat.le_trans ht (Nat.le_of_dvd (corner_num_pos hz') (cut_num_dvd hp hq hz' hw)))))

end A211384Rounding
#print axioms A211384Rounding.Peak.num_four
#print axioms A211384Rounding.Peak.cut_four_descent
