import A211384Track22FiniteEndThirdDifference
import A211384Track22InterpShiftSemi

/-!
# Two intervals of length independent of the largest prime
-/
namespace A211384Rounding

variable {q z r s t x y b c v n : Nat}

theorem end_small_pair (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hi : r≠s) (hn : r*(s*t)<n) (hh : 2*a (r*(s*t)-1)<a (r*(s*t)))
    (hm : multiplier (r*s)=1) : a (r*(s*t))*a t=a (r*t)*a (s*t) := by
  have hr' := hr.large
  have hs' := hs.large
  have ht' := ht.large
  have hv := Nat.mul_le_mul hs' ht'
  have hu := lt_index hr' (by omega : 0<s*t)
  have hd := end_pair_product hr hs (by omega : 0<t)
  have hz : multiplier (r*(s*t))=1 := by
    rw [multiplier,reset_large (by omega) hh,Nat.div_self (modulus_pos _)]
  rw [←Finset.prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨Nat.dvd_refl t,by omega⟩),hz,
    Nat.mul_one] at hd
  have he : (Nat.divisors t).erase t={1} := by
    ext d
    simp only [Finset.mem_erase,Nat.mem_divisors,Finset.mem_singleton]
    constructor
    · exact fun hd => (ht.factors d hd.2.1).resolve_right hd.1
    intro hd
    subst d
    exact ⟨by omega,Nat.one_dvd _,by omega⟩
  rw [he,Finset.prod_singleton,Nat.mul_one,hm] at hd
  have ha := Nat.eq_one_of_dvd_one hd
  have hf : Face r s t := by
    rw [Face,←end_pair_mul hr' hs' (by omega : 0<t),ha,Nat.one_mul]
  exact face_product (hf.tie h hr hs hi ht' hn).2.2.1

theorem end_short_rise (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hi : r≠s) (hl : 3≤t) (hn : r*(s*t)<n)
    (hh : 2*a (r*(s*t)-1)<a (r*(s*t))) (hm : multiplier (r*s)=1) :
    2*(a (r*(t-1))*a (s*(t-1))) < a (r*t)*a (s*t) := by
  have hr' := hr.large
  have hs' := hs.large
  have hv := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (by omega : t-1<t) (by omega : 0<s)) (by omega : 0<r)
  have ht' := h.product (by omega : 0<r) (by omega : 0<s) (by omega : 1<t-1)
    (by by_cases h₂ : r=2; exact .inr (odd_prime_not_even hs (by omega))
        exact .inl (odd_prime_not_even hr (by omega))) (by omega)
  rw [←end_small_pair h hr hs ht hi hn hh hm]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht') ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega))) hh)
    (term_mono (by omega)) (positive (by omega))

theorem end_semi_margin (hr : IsPrime r) (ht : IsPrime t)
    (hb : (v+1)*a r≤Q 2 t) : v*a (r*t)≤(v+1)*a (r*t-1) := by
  have hr' := hr.large
  have ht' := ht.large
  have hh := Nat.mul_le_mul hr' ht'
  have he := step_le (by omega : 3≤r*t)
  have ha := Nat.mul_le_mul_right (a t) hb
  rw [quot,Nat.mul_assoc] at ha
  have hd := Nat.le_trans (Nat.mul_le_mul_left _ (semi_mod hr ht))
    (Nat.le_trans ha (term_mono (Nat.mul_le_mul_right _ hr')))
  have hu := Nat.mul_le_mul_left v he
  rw [Nat.mul_add] at hu
  rw [Nat.succ_mul] at hd ⊢
  omega

end A211384Rounding
#print axioms A211384Rounding.end_small_pair
#print axioms A211384Rounding.end_short_rise
#print axioms A211384Rounding.end_semi_margin
