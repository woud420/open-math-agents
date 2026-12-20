import A211384Track22FiniteSpanGridPaidSurge

/-!
# Produce a large source subject to the global and local cofactor restrictions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z B D : Nat}

def SpanTightSurge (r x B L : Nat) :=
  ∃ i, CornerIndex x i ∧ ¬r∣x/i ∧ (∀ k, r^k∣x → r^k∣i) ∧
    x/i<spanLimit r x 4 ∧
    (∀ d, d∣x/i → ¬2∣d → d≤B → d<spanBound r (r*x) 4) ∧
    a (r*x-1)<Nat.gcd (multiplier (r*i)) (K r x)^(2*(L-1)*(x/i))

theorem Peak.span_paid_surge (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hr : IsPrime r) (he : z=r*x) (hx : 1<x) (hD : 0<D) (hl : D^2≤a (z-1)) :
    SpanPaidSurge r x (z-1) 1 D := by
  have hv := Nat.mul_le_mul_right x hr.large
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two,he] at hm
  rw [he] at hl ⊢
  exact A211384Rounding.span_paid_surge hr hx (by omega) (by omega) hm hD hl

theorem Peak.span_tight_surge (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hr : IsPrime r) (he : z=r*x) (hx : 1<x)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*(B^spanGridDepth z)^4≤q)
    (hb : 1<B) (hl : x≤m*x.totient) :
    SpanTightSurge r x B m := by
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx' := Nat.zero_lt_of_lt hx
  have hu : x∣z := by rw [he];exact Nat.dvd_mul_left ..
  have hv := Nat.le_of_dvd (by omega : 0<z) hu
  have hn := Nat.le_trans hv (Nat.le_mul_of_pos_left z (Nat.mul_pos
    (by decide : 0<2) (Nat.zero_lt_of_lt h.pair.right.large)))
  have hw := (h.high_slot (by omega) hs hf hh).2.1
  rw [he] at hw
  let D := spanReserve r x 4*spanLocalizedCut r x B 4
  have hD : 0<D := Nat.mul_pos (span_reserve_pos hr' hx' _)
    (span_localized_cut_pos hr' hx' _ _)
  have h₀ : D^2≤a (z-1) := by
    have h₁ := Nat.mul_le_mul (h.before.span_reserve_strict hr hx hw hn 4)
      (h.before.span_localized_cut hr hx hw hn B 4)
    rw [←Nat.mul_pow,←Nat.pow_two (a ..)] at h₁
    apply Nat.le_trans _ (term_mono (by omega : x-1≤z-1))
    apply Nat.le_of_not_lt
    intro hm
    have := Nat.pow_lt_pow_left hm (by decide : 2≠0)
    rw [←Nat.pow_mul] at this
    exact Nat.not_lt_of_ge h₁ this
  obtain ⟨i,hi,hi'⟩ := (h.span_paid_surge hz hs hf hh hr he hx hD h₀).linear hr' hx hl
  obtain ⟨hi₁,hi₂⟩ := span_paid_split hi
  obtain ⟨hv,hh',hd',ht⟩ := tie_supply_iff.mp hi₁
  have h₁ : CornerIndex x i := ⟨hv,hh',hd'⟩
  obtain ⟨ha,hb'⟩ := h₁.exact hr (fun h=>ht (Nat.dvd_trans h (Nat.dvd_mul_left ..)))
  rw [he] at hi'
  refine ⟨i,h₁,ha,hb',span_reserve_fresh hr' hx (by decide) hi₁,?_,hi'⟩
  intro d hd' ho hl
  rw [←he]
  exact h.span_localized_fresh hz hs hf hh hd hq hb hu hr' (by decide) hi₂ hd' ho hl

end A211384Rounding
#print axioms A211384Rounding.Peak.span_paid_surge
#print axioms A211384Rounding.Peak.span_tight_surge
