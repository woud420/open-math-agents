import A211384Track22FiniteSpanGridSurge

/-!
# Deep greedy jump obstruction at any prime factor of the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

def spanGridCostAt (z r k : Nat) :=
  (tieThreshold r (2*(k+2)*2))^spanGridDepth z

def SpanGridSurge (r x k : Nat) :=
  ∃ i, 0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
      a (r*x-1)<Nat.gcd (multiplier (r*i)) (K r x)^(2*(spanGridRatio (r*x)-1)*(x/i))

theorem Peak.span_grid_surge (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hr : IsPrime r) (hxr : z=r*x) (hx : 1<x)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : spanGridStart z≤q) (hq' : 24*(spanGridCostAt z r k)^4≤q)
    (ht : (spanGridCostAt z r k)^((k+2)*(k+1))<x) :
    SpanGridSurge r x k := by
  have hm := h.span_totient_surge_at (t:=1) hz hs hf hh hr hxr hx hd hq' ht
  have hw := h.span_grid_ratio hz hs hf hh hd hq (by rw [hxr];exact Nat.dvd_mul_left x r : x∣z)
  have he : 1*(1+1)*(x-x.totient)≤2*(spanGridRatio z-1)*1*x.totient := by
    rw [one_mul,mul_one,mul_assoc,Nat.sub_mul,one_mul]
    exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hw _)
  obtain ⟨i,e,hi,hv,hd,h₁,h₂,h₃,h₄,h₅⟩ := hm.linear hx (by decide : 0<1) he
  have hr' := hr.large
  have h₆ := mul_pos_of_step (Nat.mul_pos (by omega : 0<r) hi)
  have h₇ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h₆) (Nat.dvd_gcd h₃ h₄)
  rw [Nat.pow_one,hxr] at h₅
  exact ⟨i,hi,hv,hd,h₁,h₂,Nat.lt_of_lt_of_le h₅ (Nat.pow_le_pow_left h₇ _)⟩

theorem Peak.span_grid_surge_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots 2 q z+1))
    (hr : IsPrime r) (hxr : z=r*x) (hx : 1<x)
    (hq : spanGridStart z≤q) (hq' : 24*(spanGridCostAt z r k)^4≤q)
    (ht : (spanGridCostAt z r k)^((k+2)*(k+1))<x)
    (hl : ¬SpanGridSurge r x k)
    (hu : 6*Q q (z-1)≤Q q z*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  have hc := hr.large
  apply h.test_descent (by omega) (by rw [hxr];exact Nat.not_prime_mul (by omega) (by omega))
  intro hf
  have hd := (h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hu)
  exact hl (h.span_grid_surge hz hs hf hh hr hxr hx hd hq hq' ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_surge
#print axioms A211384Rounding.Peak.span_grid_surge_descent
