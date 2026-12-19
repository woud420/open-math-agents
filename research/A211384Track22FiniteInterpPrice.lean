import A211384Track22FiniteInterp

/-!
# Eliminating the endpoint jump by earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.required_charges (h : Peak 2 q (r*(s*x)))
    (hr : IsPrime r) (ht : IsPrime s) (hl : r<s) (hx : r≤q*x) (ho : 3≤r ∨ 13≤s)
    (hz : 24≤r*(s*x)) (hb : 0<b) (hs : (test 2 q (r*(s*x))).oneSided b)
    (hf : (test 2 q (r*(s*x))).fits b) :
    G r s (q*x)^2 * Q 2 (r*(s*x)) <
      (lowerCharges q r s x * Q 2 (q*(r*(s*x))))^2 := by
  have hq := h.pair.right.large
  have hu := hr.large
  have hp := Nat.pos_of_mul_pos_left (by omega : 0<q*x)
  have hv := Nat.le_of_dvd (lowerCharges_pos hq hu ht.large hp)
    (h.end_pair_required hr ht hp (h.step_required hz hb hs hf))
  rw [Nat.mul_pow]
  exact Nat.lt_of_lt_of_le (h.side_ratio hr ht hl hx ho (by omega) hb hs hf)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _))

theorem Peak.earlier_charges (h : Peak 2 q (r*(s*x)))
    (hr : IsPrime r) (ht : IsPrime s) (hl : r<s) (hx : r≤q*x) (ho : 3≤r ∨ 13≤s)
    (hi : 26 ≤ i) (hy : i ≤ r*(s*x)) (hc : ¬Nat.Prime i) (hd : d∣a i)
    (hs : (test 2 q (r*(s*x))).oneSided (proposal a i d (r*(s*x))))
    (ht' : (lowerCharges q r s x * Q 2 (q*(r*(s*x))))^2 ≤ G r s (q*x)^2 * Q 2 (r*(s*x))) :
    FailedComposite 2 q (r*(s*x)) ∧ Earlier (2*q*(r*(s*x))) := by
  have hn : ¬(test 2 q (r*(s*x))).fits (proposal a i d (r*(s*x))) :=
    fun hf=>Nat.not_le_of_lt (h.required_charges hr ht hl hx ho (by omega) proposal_pos hs hf) ht'
  exact ⟨⟨i,d,hi,hy,hc,hd,hn⟩,composite_from_failure h hi hy hc hd hn⟩

theorem Peak.earlier_triple_charges (h : Peak 2 q (r*(s*t)))
    (hr : IsPrime r) (hu : IsPrime s) (ht : IsPrime t)
    (hl : r<s) (hx : r≤t) (ho : 3≤r ∨ 13≤s)
    (hi : 26 ≤ i) (hy : i ≤ r*(s*t)) (hc : ¬Nat.Prime i) (hd : d∣a i)
    (hs : (test 2 q (r*(s*t))).oneSided (proposal a i d (r*(s*t))))
    (hb : (multiplier (r*s)*multiplier (q*(r*s))*Q 2 (q*(r*(s*t))))^2 ≤
      G r s (q*t)^2 * Q 2 (r*(s*t))) :
    FailedComposite 2 q (r*(s*t)) ∧ Earlier (2*q*(r*(s*t))) :=
  h.earlier_charges hr hu hl (Nat.le_trans hx (Nat.le_mul_of_pos_left _
    (by have := h.pair.right.large;omega))) ho hi hy hc hd hs (by rwa [lowerCharges_prime ht])

end A211384Rounding
#print axioms A211384Rounding.Peak.required_charges
#print axioms A211384Rounding.Peak.earlier_charges
#print axioms A211384Rounding.Peak.earlier_triple_charges
