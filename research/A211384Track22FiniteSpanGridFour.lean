import A211384Track22FiniteSpanGridLive

/-!
# Four simultaneous losses with bounded cofactors at the common product
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

def SpanCornerFour (p q z b : Nat) :=
  ∃ i j t k, SpanCornerPoint p z i ∧ SpanCornerPoint q z j ∧ IsPrime t ∧ 0<k ∧ b<t^k ∧
    CornerSupply p z b (t^k) i ∧ CornerSupply q z b (t^k) j ∧
    t^k∣lossDiv p q z ∧ Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧ CornerEdges p q z i j (t^k)

theorem Peak.span_corner_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (ht : (cornerFee b z*(u*u*multiplier (p*q*z)))^4≤a (z-1)) :
    SpanCornerFour p q z b := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hq') hz')
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  obtain ⟨i,j,t,k,hi,hj,he,hk,hw,hd,hl,h₁,h₂,_⟩ :=
    h.span_corner_live hz hs hf hh ht hv hb (tie_totient_ratio hz')
  obtain ⟨hy,hg⟩ := corner_settled hp' hq' hz' hi.1 hj.1 hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp' hq' hz'),
    ←need_greedy hp' hq' hz'] at hl
  exact ⟨i,j,t,k,hi,hj,he,hk,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),
    hy,(hi.1.sep hj.1 hy).2.2,hg⟩

theorem span_corner_fee (b d : Nat) :
    ∃ w, ∀ n z m, Prior n → w≤z → z≤n → m≤z^d → (cornerFee b z*m)^4≤a (z-1) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (10*b*2*4+d*4)
  refine ⟨w+27,?_⟩
  intro n z m h hz hn hm
  have hv := hw _ _ h (by omega) hn
  have hl := Nat.sqrt_lt_self (by omega : 1<z)
  rw [cornerFee,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  have he : 10*b*(2*z.log2-1)*4≤z.log2*(10*b*2*4) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le (2*z.log2) 1)))
      (Nat.le_of_eq (by ring))
  have hh := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [Nat.pow_mul 2 z.log2] at hh
  have hh := Nat.le_trans hh (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : z≠0)) _)
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_left (2^4) hh) (Nat.pow_le_pow_left hm 4)
  rw [Nat.mul_assoc _ (z^_),←Nat.pow_mul,←Nat.pow_add z] at hu
  rw [Nat.one_mul] at hv
  exact Nat.le_trans hu (Nat.le_trans (by omega) (term_mono (by omega : Nat.sqrt z≤z-1)))

theorem span_corner_four_uniform (b d : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z u, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → CornerLower p q z u → 0<u →
      u*u*multiplier (p*q*z)≤z^d → SpanCornerFour p q z b := by
  obtain ⟨w,hw⟩ := span_corner_fee b d
  refine ⟨w+27,?_⟩
  intro p q z u h hz hs hf hh hu hu' hm
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact h.span_corner_four (by omega) hs hf hh hu hu' hb (hw _ _ _ h.before (by omega) hn hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_corner_four
#print axioms A211384Rounding.span_corner_fee
#print axioms A211384Rounding.span_corner_four_uniform
