import A211384Track22RecoverScaleSmall

/-!
# All selected semiprime falls are at doubled primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem scale_paid :
    ∀ᶠ z : ℕ in atTop, ∀ n q b i, SlowLoss n z q → (2*z+2)/3 ≤ b →
      4*b ≤ 3*z → PaidFall z (2*b) i → ¬ShiftTriple i →
      ∃ s, s.Prime ∧ 2 < s ∧ i=2*s ∧ Q 2 (s-1)<Q 2 s := by
  filter_upwards [scale_small_base,scale_three (18*a 3)] with z hz ht
  intro n q b i h hb hl hi hh
  obtain ⟨r,s,hr,hs,hg,he,hu⟩ := hi.primes h.first.base hh
  have hn := h.first.binary.1
  have hw := h.wide
  have hv := h.high
  have ha := hz n _ _ _ _ _ _ h.first (by omega) hi hr hs he hg.le
  have hd : r=2 := by
    have hm := hr.two_le
    by_contra! hx
    have hv : r=3 := by omega
    subst r
    have hx := hi.left
    have hy := hi.right
    have he' := ht n q b s h hb hl (by omega) (by omega)
    apply (hi.pair_price h.first.after_two hr hs he).not_ge
    exact (by ring : 18*z*(a 3*a s)=18*a 3*z*a s).le.trans he'.le
  subst r
  exact ⟨s,hs,hg,he,hu⟩

theorem scale_paid_crowd (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q b, SlowLoss n z q → (2*z+2)/3 ≤ b →
      4*b ≤ 3*z → (∃ i ∈ paidFalls z (2*b), ShiftTriple i) ∨
        PrimeFalls z (2*b) 2 (paidFalls z (2*b)) ∧
        Q 2 b < 144*#(paidFalls z (2*b)) ∧ c*z^3 < #(paidFalls z (2*b))^5 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (scale_double (144^5*c*2^3))
  filter_upwards [scale_paid,eventually_ge_atTop (2*w+8838*8838)] with z hz ht
  intro n q b h hb hl
  by_cases he : ∃ i ∈ paidFalls z (2*b), ShiftTriple i
  · exact .inl he
  right
  push Not at he
  have hn := h.first.binary.1
  have hu := h.wide
  have hv := h.first.jump_rest h.prime (by omega) hu h.drop
    (by omega : 2*((2*z+2)/3) ≤ 2*b) (by omega)
  have hm := paid_mass (by omega) (by omega) hv
  have hc := h.first.paid_count hl hm he
  refine ⟨⟨Nat.prime_two,subset_rfl,fun i hi =>
    hz _ _ _ _ h hb hl (mem_paid.mp hi) (he i hi)⟩,hc,?_⟩
  have hh := (hw b (by omega) _ _ _ _ h.first (by omega)).trans
    (Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0))
  rw [Nat.mul_assoc (144^5*c),←Nat.mul_pow,Nat.mul_assoc,Nat.mul_pow 144] at hh
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : z ≤ 2*b) _)).trans_lt
    (Nat.lt_of_mul_lt_mul_left hh)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_paid
#print axioms A211384Rounding.LastFall.scale_paid_crowd
