import A211384Track22FiniteSpanArchSet

/-!
# Uniform count of odd divisors immediately below twice any small odd prime factor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B D : Nat}

theorem Peak.span_arch_count (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 24*B^4≤q) (hp : Factor z p) (hp' : 2<p) (hb : 2*p^2≤B^2)
    (hD : 5^D≤B) (hD' : 0<D) :
    (spanArchSet z p).card≤2 ∨
      ((spanArchSet z p).card-2)*D<(spanTailSet z B).card ∧
      (∃ f, SpanPacket z f ∧ 2*(spanArchSet z p).card≤f.card ∧ ∃ d∈f,B<d) := by
  by_cases h₀ : (spanArchSet z p).card≤2
  · exact .inl h₀
  right
  have h₁ := Finset.card_pos.mp (by omega : 0<(spanArchSet z p).card)
  let r := (spanArchSet z p).min' h₁
  let s := (spanArchSet z p).max' h₁
  have hr : r∈spanArchSet z p := Finset.min'_mem _ _
  have hs' : s∈spanArchSet z p := Finset.max'_mem _ _
  have h₂ (d : Nat) (hd : d∈spanArchSet z p) : r≤d ∧ d≤s :=
    ⟨Finset.min'_le _ d hd,Finset.le_max' _ d hd⟩
  have hrs : r<s := by
    obtain ⟨d,hd,e,he,hde⟩ := Finset.one_lt_card.mp (by omega : 1<(spanArchSet z p).card)
    have := h₂ d hd
    have := h₂ e he
    omega
  obtain ⟨hw,ha,hj⟩ := span_arch_arith (span_arch_set hp.prime hp' hp.dvd hr).2.2.2.1
    (span_arch_set hp.prime hp' hp.dvd hs').2.2.2.2 hrs
  have h₃ : ∀ d∈spanArchSet z p, SpanOddDiv z d ∧ SpanOddDiv z (p*d) ∧
      p*d≤B^2 ∧ r≤d ∧ d≤s := by
    intro d hd
    obtain ⟨hu,hv,hb',_⟩ := span_arch_set hp.prime hp' hp.dvd hd
    exact ⟨hu,hv,Nat.le_trans hb' hb,h₂ _ hd⟩
  have h₄ : SpanOddDiv z p := ⟨hp.prime.large,odd_prime_not_even hp.prime hp',hp.dvd⟩
  have hv : SpanFall q z := ⟨h,hz,hd⟩
  have h₅ := (h.high_slot (by omega) hs hf hh).2.1
  have h₆ := (h.step_resets (by omega) (by omega) hs hf).2.1
  exact ⟨hv.arch_tail hq h₅ h₆ h₃ hr hs' hrs (by omega) hw h₄ ha hj hD hD' (by omega),
    hv.arch_packet hq h₅ h₆ h₃ hr hs' hrs (by omega) hw h₄ ha hj⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.span_arch_count
