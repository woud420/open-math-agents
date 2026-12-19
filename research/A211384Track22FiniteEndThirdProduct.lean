import A211384Track22FiniteEndThirdLedger

/-!
# An explicit bound by multipliers at divisors containing a fixed pair
-/
namespace A211384Rounding

variable {q z r s t x y b c : Nat}

theorem end_pair_product_pos (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    0<∏ d ∈ Nat.divisors x, multiplier (r*(s*d)) := by
  apply Finset.prod_pos
  intro d hd
  have hh := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hx
  exact mul_pos_of_step (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hh))

theorem end_pair_lower_nonreset (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hm : a (r*(s*x))=modulus (r*(s*x))) (hg : 1<H r s x) :
    ∃ d, d∣x ∧ d<x ∧ 1<multiplier (r*(s*d)) := by
  apply Classical.byContradiction
  intro he
  have hu := Nat.le_of_dvd (end_pair_product_pos hr.large hs.large hx)
    (end_pair_product hr hs hx)
  have hh : (∏ d ∈ Nat.divisors x, multiplier (r*(s*d)))=1 := by
    apply Finset.prod_eq_one
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have hi := Nat.pos_of_dvd_of_pos hd' hx
    have hj := Nat.le_of_dvd hx hd'
    by_cases hl : d=x
    · rw [hl,multiplier,hm,Nat.div_self (modulus_pos _)]
    have hr' := hr.large
    have hs' := hs.large
    have hp := mul_pos_of_step (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hi))
    exact Nat.le_antisymm (Nat.le_of_not_lt fun hc => he ⟨d,hd',by omega,hc⟩) hp
  omega

theorem end_pair_shifted_product (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) :
    H r s (q*x)∣∏ d ∈ Nat.divisors x, multiplier (r*(s*d))*multiplier (q*(r*(s*d))) := by
  rw [Finset.prod_mul_distrib]
  exact Nat.dvd_trans (end_pair_ledger hq hr hs hx)
    (Nat.mul_dvd_mul_right (end_pair_product hr hs hx) _)

theorem end_pair_shifted_pos (hq : 1<q) (hr : 1<r) (hs : 1<s)
    (hx : 0<x) :
    0<∏ d ∈ Nat.divisors x, multiplier (r*(s*d))*multiplier (q*(r*(s*d))) := by
  apply Finset.prod_pos
  intro d hd
  have hh := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hx
  have hu := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hh)
  exact Nat.mul_pos (mul_pos_of_step hu) (mul_pos_of_step (Nat.mul_pos (by omega) hu))

theorem end_pair_shifted_reset (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hz : a (r*(s*x))=modulus (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    H r s (q*x)∣∏ d ∈ (Nat.divisors x).erase x,
      multiplier (r*(s*d))*multiplier (q*(r*(s*d))) := by
  have hd := end_pair_shifted_product hq hr hs hx
  rwa [←Finset.prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨Nat.dvd_refl x,by omega⟩),
    show multiplier (r*(s*x))=1 by rw [multiplier,hz,Nat.div_self (modulus_pos _)],
    show multiplier (q*(r*(s*x)))=1 by rw [multiplier,hm,Nat.div_self (modulus_pos _)],
    Nat.mul_one] at hd

end A211384Rounding
#print axioms A211384Rounding.end_pair_product_pos
#print axioms A211384Rounding.end_pair_lower_nonreset
#print axioms A211384Rounding.end_pair_shifted_product
#print axioms A211384Rounding.end_pair_shifted_pos
#print axioms A211384Rounding.end_pair_shifted_reset
