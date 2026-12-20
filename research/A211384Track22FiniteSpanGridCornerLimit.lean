import A211384Track22FiniteSpanGridCorner

/-!
# A uniform test using only sources with small cofactors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_corner_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) (hr : z≤r*z.totient)
    (hv : ¬SpanCorner p q z b r) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>hv (h.span_corner hz hs hf hh ht hr))

theorem span_corner_uniform (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → SpanCorner p q z b (tieRho z) := by
  obtain ⟨w,hw⟩ := corner_fee_bound b
  refine ⟨w+27,?_⟩
  intro p q z h hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact h.span_corner (by omega) hs hf hh (hw _ _ h.before (by omega) hn)
    (tie_totient_ratio (by omega))

theorem span_reserve_bound (_hp : 1<p) (hx : 0<x) (t : Nat) :
    spanLimit p x t≤ x.divisors.card^(4*(t+1)*((2*p+1).log2+1)) := by
  have hd : x.divisors.card ≠ 0 := (Finset.card_pos.mpr
    (show x.divisors.Nonempty from ⟨_,Nat.mem_divisors_self _ hx.ne'⟩)).ne'
  unfold spanLimit spanWidth
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=2*p+1)).le _)
  rw [←Nat.pow_mul,show ((2*p+1).log2+1)*(4*(t+1)*x.divisors.card.log2)=
    x.divisors.card.log2*(4*(t+1)*((2*p+1).log2+1)) by ac_rfl,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le hd) _

theorem span_reserve_mono (hp : 1<p) (hx : 0<x) (hl : p≤q) :
    spanLimit p x t≤x.divisors.card^(4*(t+1)*((2*q+1).log2+1)) :=
  Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*p+1≤2*q+1) _)
    (span_reserve_bound (by omega : 1<q) hx t)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_corner_descent
#print axioms A211384Rounding.span_corner_uniform
#print axioms A211384Rounding.span_reserve_bound
#print axioms A211384Rounding.span_reserve_mono
