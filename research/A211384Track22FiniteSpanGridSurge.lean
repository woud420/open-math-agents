import A211384Track22FiniteSpanGridBudget

/-!
# Cutting out all small sources at a variable depth
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem Prior.span_totient_surge (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x))
    (hl : (spanOffset p x (k+1) (t+1))^((k+2)*(k+1))<x) :
    TieTotientSurge p x v t k := by
  let D := spanBudget p x (k+1) (t+1)
  let d := D*a x
  let G := tieGain p d (tieSupply p x d)
  have hp' := hp.large
  have hx' : 0<x := by omega
  have hD : 0<D := span_budget_pos (by omega) hx' _ _
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hm := tie_gain_supply hp hx' hd (Nat.dvd_mul_left ..)
  have hg : a v < G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v),Nat.mul_assoc G]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu)) (Nat.lt_of_lt_of_le hc hm)
  have hh := Nat.pow_lt_pow_left hg (by omega : t+1≠0)
  rw [Nat.pow_succ (a v),Nat.mul_pow] at hh
  by_contra he
  have ht := tie_totient_spend (d:=d) (t:=t) hx (by omega : 0<p) (by omega : 0<v) (by
    intro i hi
    apply Nat.le_of_not_lt
    intro hy
    obtain ⟨hi',hh,hv,_⟩ := tie_supply_iff.mp hi
    obtain ⟨ht,he'⟩ := span_budget_fresh (by omega : 0<p) hx hl (by omega) hi
    exact he ⟨i,_,hi',hh,hv,ht,he',tie_increment_charge (by omega) hi',
      Nat.dvd_trans (tie_increment_factor (by omega) hi' (Nat.dvd_mul_left ..))
        (tie_at_K hp' (by omega) hi' hh hv),hy⟩)
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ht (h.span_budget_price hp hx hs hv hn
    (k+1) (by omega : 0<t+1))) hh

theorem Peak.span_totient_surge (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hr : IsPrime r) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (spanOffset r x (k+1) (t+1))^((k+2)*(k+1))<x) :
    TieTotientSurge r x (r*x-1) t k := by
  have hu := Nat.mul_le_mul_right x hr.large
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two] at hm
  exact h.before.span_totient_surge hr hx (h.high_slot (by omega) hs hf hh).2.1
    (by omega) (by omega) (by omega) hm ht

theorem Peak.span_totient_surge_at (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hr : IsPrime r) (hxr : z=r*x) (hx : 1<x)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 24*((tieThreshold r (2*(k+2)*(t+1)))^spanGridDepth z)^4≤q)
    (ht : ((tieThreshold r (2*(k+2)*(t+1)))^spanGridDepth z)^((k+2)*(k+1))<x) :
    TieTotientSurge r x (z-1) t k := by
  subst z
  have hv : 1<tieThreshold r (2*(k+2)*(t+1)) := Nat.one_lt_pow (by positivity)
    (by have := hr.large;omega)
  have hm := span_short_bound h hz hs hf hh hd hq hv (Nat.dvd_mul_left x r)
  exact h.span_totient_surge hz hr hx hs hf hh (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hv) hm) _) ht)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_totient_surge
#print axioms A211384Rounding.Peak.span_totient_surge
#print axioms A211384Rounding.Peak.span_totient_surge_at
