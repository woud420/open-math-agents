import A211384Track22FiniteSpanRiseCount
import A211384Track22FiniteSpanGridDensity

/-!
# A uniform prime interval obstruction independent of the multiplier
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_threshold (hq : 4*2^k≤q+1) :
    14*12^k≤q^4 := by
  have hp : 3*2^k≤q := by have := Nat.two_pow_pos k;omega
  have hh := Nat.pow_le_pow_left hp 4
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul] at hh
  exact Nat.le_trans (Nat.mul_le_mul (by decide : 14≤3^4)
    (Nat.pow_le_pow_left (by decide : 12≤2^4) _)) hh

theorem Peak.span_rise_all (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hu : 0<u) (hb : RungEarly q z u b) (hb' : 0<b)
    (hm : (q^4*b)^2≤z) :
    RungPack z q u (2*((k+1)*u)) ∧
      q^(u*(2*((k+1)*u)+1))≤z ∧ 2*((k+1)*u)<z.primeFactors.card := by
  have hl : q^4*b≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];exact hm)
  have hx := Nat.le_sqrt.mpr (by omega : 2*2≤z)
  have hh' := h.span_rise_count hz hs hf hh hd hq hu hb hb'
    (Nat.le_trans (Nat.mul_le_mul_right _ (span_rise_threshold hq))
      (Nat.le_trans hl (above (by omega)).le))
  exact ⟨hh',A211384Rounding.span_grid_density (by omega) h.pair.right.large hh'⟩

theorem Peak.span_rise_above (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hu : 0<u) (hl : ∀ r∈z.primeFactors,r=q ∨ q^u<r) (hm : q^8≤z) :
    RungPack z q u (2*((k+1)*u)) ∧
      q^(u*(2*((k+1)*u)+1))≤z ∧ 2*((k+1)*u)<z.primeFactors.card := by
  have hw : RungEarly q z u 1 := fun r hr hv hn=>
    False.elim (Nat.not_lt_of_ge hv ((hl r hr).resolve_left hn))
  exact h.span_rise_all hz hs hf hh hd hq hu hw (by decide)
    (by rw [Nat.mul_one,←Nat.pow_mul];exact hm)

end A211384Rounding
#print axioms A211384Rounding.span_rise_threshold
#print axioms A211384Rounding.Peak.span_rise_all
#print axioms A211384Rounding.Peak.span_rise_above
