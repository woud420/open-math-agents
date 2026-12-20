import A211384Track22FiniteSpanRiseResidual

/-!
# A cluster on one side of the opposite prime or a single exceptional deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

def SpanRiseEither (z q t : Nat) :=
  ∃ e, ScalePacket z 1 q e ∧ Nat.log 2 (q+1)≤e.card ∧
    ( (∀ r∈e,r<q ∧ r≤2^(29*t)) ∨ (∀ r∈e,q<r ∧ r≤2^(4*t)) )

theorem Peak.span_rise_either (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 7≤q)
    (ht : z≤2^(t^2)) (hz' : 196≤z) :
    SpanRiseEither z q t ∨ ∃ r∈z.primeFactors,r<q ∧ a (Nat.sqrt z)<13*spanRisePart q z r := by
  have hk : 3≤Nat.log 2 (q+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  by_cases he : SpanRiseCluster z q t
  · obtain ⟨e,he,hv,hw⟩ := he
    exact .inl ⟨e,⟨fun r hr=>⟨(he.1 _ hr).1,(he.1 _ hr).1.prime.large⟩,he.2⟩,
      hv,.inr (fun r hr=>⟨(he.1 _ hr).2,hw _ hr⟩)⟩
  let k := Nat.log 2 (q+1)-2
  let e := rungFront q z 1
  have ha : ∀ r∈e, r∈z.primeFactors ∧ r<q := by
    intro r hr
    obtain ⟨hr,ht,hn⟩ := Finset.mem_filter.mp hr
    rw [Nat.pow_one] at ht
    exact ⟨hr,by omega⟩
  by_cases hc : e.card≤2*k
  · right
    by_contra! hn
    have hb := span_rise_residual_bound (by omega : 0<q) (by unfold k;omega : 0<k)
      hz' hc (fun r hr=>hn r (ha r hr).1 (ha r hr).2)
    exact Nat.not_le_of_gt (h.span_rise_lcm hz hs hf hh hd hq ht he rfl) hb
  left
  have ht' : 0<t := by
    by_contra! hu
    rw [show t=0 by omega] at ht
    norm_num at ht
    omega
  have hv := h.span_grid_square_log hz hs hf hh ht' hd
    (Nat.le_trans ht (by rw [Nat.pow_two];exact Nat.pow_le_pow_left (by decide) _))
  have hl : q≤2^(29*t) := by
    apply Nat.le_trans hv.le
    apply Nat.le_trans (Nat.mul_le_mul (by decide : 24≤2^5) (Nat.pow_le_pow_left
      (by decide : 6≤2^3) _))
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨e,⟨?_,?_⟩,by unfold k at hc;omega,.inl (fun r hr=>⟨(ha _ hr).2,
      Nat.le_trans (ha _ hr).2.le hl⟩)⟩
  · intro r hr
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp (ha _ hr).1
    exact ⟨⟨prime_iff.mpr hp,hv⟩,hp.one_lt⟩
  intro r hr s hs
  exact Nat.lt_of_lt_of_le (ha _ hr).2 (Nat.le_mul_of_pos_right _
    (Nat.mem_primeFactors.mp (ha s hs).1).1.pos)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_either
