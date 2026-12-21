import A211384Track22FiniteOrbitSpanSmall

/-!
# A short pair among the odd prime divisors of the half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_least_two (x : Nat) : TieLeast 2 (2*x) :=
  ⟨twoPrime,fun _ hr=>hr.1.large⟩

theorem Peak.orbit_span_close (h : Peak p q (2*x)) (hz : 27≤(2*x))
    (hs : (test p q (2*x)).oneSided (a ((2*x)-1)+2)) (hf : (test p q (2*x)).fits (a ((2*x)-1)+2))
    (hh : a ((2*x)-1)<2*(slots p q (2*x)+1))
    (hk : 1<k) (hl : Nat.log 2 x<k*k)
    (hm : (3*multiplier (p*q*(2*x)))^2≤a x.sqrt) :
    ∃ r s, Factor x r ∧ Factor x s ∧ 2<s ∧ s<r ∧ r<2*s ∧ r≤2^k := by
  apply orbit_span_near
  intro hv
  have ht := h.rung_least_thin hz hs hf hh (orbit_least_two x) (by omega) hk hm
    (by omega : 0<k) (rung_exp_range (by decide : 1<2) hk).2.1 hv
  exact orbit_span_panel_limit (by omega : 0<x) hl _ ht

theorem Prior.orbit_span_close (h : Prior n) (hn : 2*x≤n) (hx : 1<x)
    (ha : a (2*x)=modulus (2*x)) (hs : SmallFour (2*x))
    (hk : 1<k) (hl : Nat.log 2 x<k*k) (hc : c^k≤a x.sqrt^(k-1))
    (hm : a (2*x-1)^3<c*a (2*x)) :
    ∃ r s, Factor x r ∧ Factor x s ∧ 2<s ∧ s<r ∧ r<2*s ∧ r≤2^k := by
  apply orbit_span_near
  intro hv
  have ht := h.rung_band_thin twoPrime hx hn hs (by omega : 0<k)
    (Nat.le_self_pow (by omega : k≠0) 2) (rung_exp_range (by decide : 1<2) hk).2.1 ha
    (rung_front_paid 2 x k) (rung_paid_pos (by decide)) hm hc
    (rung_thin_cost (by decide : 1<2) hx (orbit_least_two x).rung_front hv)
  exact orbit_span_panel_limit (by omega : 0<x) hl _ ht

end A211384Rounding
#print axioms A211384Rounding.orbit_least_two
#print axioms A211384Rounding.Peak.orbit_span_close
#print axioms A211384Rounding.Prior.orbit_span_close
