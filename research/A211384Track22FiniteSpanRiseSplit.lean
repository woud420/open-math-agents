import A211384Track22FiniteSpanRiseTrade

/-!
# Dense intervals beyond any sparse initial segment
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_strong (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hu : 0<u) (hb : RungEarly q z u b) (hb' : 0<b)
    (hm : (14*12^k*b)^u*a (z-1)^(m+1) ≤
      a (z-1)^(2*(k+1)*u)*a (Nat.sqrt z)^m) :
    RungPack z q u (m+1) := by
  by_contra! he
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.2
  have hq' : 3≤q := by have := h.pair.right.large;have := h.pair.odd;omega
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have hl := h.before.rung_rest_roots h.pair.right hz hn hv.2.1 hq' hu he
  have ht := Nat.le_of_dvd (Nat.mul_pos hb' (Finset.prod_pos
    (fun _ hr=>q_pos (by omega : 0<q) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
    (rung_rest_quot h.pair.right (by omega) ha hb)
  have hd := Nat.pow_lt_pow_left (Nat.lt_of_lt_of_le (h.span_rise_floor hz hs hf hh hd hq)
    (Nat.mul_le_mul_left _ ht)) (by omega : u≠0)
  rw [←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_pow (14*12^k*b)] at hd
  have hr : 0<a (Nat.sqrt z)^m := pow_pos (positive (Nat.sqrt_pos.mpr (by omega))) _
  have hs' := Nat.mul_lt_mul_of_pos_right hd hr
  rw [Nat.mul_assoc ((14*12^k*b)^u)] at hs'
  exact Nat.not_lt_of_ge hm (Nat.lt_of_lt_of_le hs' (Nat.mul_le_mul_left _ hl))

theorem Peak.span_rise_split (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hk : 0<k) (hu : 0<u) (hv : v+w=2*k)
    (hl : ∀ r∈rungFront q z u,q<r) (hw : ScaleWidth q (rungFront q z u) (v+1))
    (hz' : 196≤z) : RungPack z q u ((w+1)*u) := by
  have hp := h.pair.right.large
  have hm := span_rise_trade hk hz' hu hv hp hl hw
  have h₁ : 1≤(w+1)*u := Nat.mul_pos (by omega) hu
  have h₂ := h.span_rise_strong (m:=(w+1)*u-1) hz hs hf hh hd hq hu
    (rung_front_paid q z u) (rung_paid_pos (by omega))
    (by rw [Nat.sub_add_cancel h₁];exact hm)
  rwa [Nat.sub_add_cancel h₁] at h₂

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_strong
#print axioms A211384Rounding.Peak.span_rise_split
