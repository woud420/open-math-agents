import A211384Track22FiniteCornerEdges

/-!
# One prime power on all four comparisons at the same product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerFour (p q z b : Nat) :=
  ∃ i j t k, IsPrime t ∧ 0<k ∧ b<t^k ∧
    CornerSupply p z b (t^k) i ∧ CornerSupply q z b (t^k) j ∧
    t^k∣lossDiv p q z ∧ Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧ CornerEdges p q z i j (t^k)

theorem Peak.corner_four (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : 2^(10*b*(2*z.log2-1))*(u*u*multiplier (p*q*z))≤slots p q z) :
    CornerFour p q z b := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz')
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  have hh := Nat.lt_of_le_of_lt ht (corner_slot_limit hp.large hq.large hz')
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,t,k,hi,hj,he,hk,hw,hd,hl,h₁,h₂,_⟩ := corner_live hp hq (by omega) ha hc hb hv
    (tie_totient_ratio hz') (by decide : 0<1) (by rw [Nat.one_mul];exact hh)
  obtain ⟨hy,hg⟩ := corner_settled hp' hq' hz' hi hj hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp' hq' hz'),
    ←need_greedy hp' hq' hz'] at hl
  exact ⟨i,j,t,k,he,hk,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),hy,(hi.sep hj hy).2.2,hg⟩

theorem Peak.corner_four_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : 2*(2^(10*b*(2*z.log2-1))*(u*u*multiplier (p*q*z)))≤a (z-1)) :
    CornerFour p q z b :=
  h.corner_four (by omega) hs hf hu hu' hb (by omega)

theorem Peak.corner_four_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (hc' : CornerRoom z b d) (hm : u*u*multiplier (p*q*z)≤z^d)
    (ht : ¬CornerFour p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  apply h.test_descent (by omega) hc
  exact fun hf=>ht (h.corner_four_high hz hs hf hh hu hu' hb (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)) (h.before.corner_height (by omega) hn hc')))

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_four
#print axioms A211384Rounding.Peak.corner_four_high
#print axioms A211384Rounding.Peak.corner_four_descent
