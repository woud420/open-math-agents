import A211384Track22FiniteSpanRiseBudget

/-!
# Exact cost of all prime factors below the opposite prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

def spanRisePart (q z r : Nat) := residual (a (q*(z/r))) (a z)

def spanRiseLCM (q z : Nat) := (rungFront q z 1).lcm (spanRisePart q z)

theorem span_rise_lcm_spec (hq : 0<q) :
    spanRiseLCM q z∣b ↔ RungEarly q z 1 b := by
  constructor
  · intro hd r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos hq (tie_mass_div hr).1))).mp
      (Nat.dvd_trans (Finset.dvd_lcm (f:=spanRisePart q z)
        (show r∈rungFront q z 1 from Finset.mem_filter.mpr ⟨hr,hv,hn⟩)) hd)
  intro he
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨hr,hv,hn⟩ := Finset.mem_filter.mp hr
  exact (residual_spec (positive (Nat.mul_pos hq (tie_mass_div hr).1))).mpr
    (he r hr hv hn)

theorem span_rise_lcm_pos (hq : 0<q) : 0<spanRiseLCM q z :=
  Nat.pos_of_dvd_of_pos ((span_rise_lcm_spec hq).mpr (rung_front_paid q z 1))
    (rung_paid_pos hq)

theorem span_rise_lcm_dvd (hq : 0<q) : spanRiseLCM q z∣Q q z := by
  apply (span_rise_lcm_spec hq).mpr
  intro r hr _ _
  rw [quot]
  exact divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1))

def SpanRiseCluster (z q t : Nat) :=
  ∃ e, ScalePacket z q q e ∧ Nat.log 2 (q+1)≤e.card ∧ ∀ r∈e,r≤2^(4*t)

theorem Peak.span_rise_lcm (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 7≤q)
    (ht : z≤2^(t^2)) (he : ¬SpanRiseCluster z q t)
    (hk : k=Nat.log 2 (q+1)-2) :
    a (Nat.sqrt z)^(2*k)<14*12^k*spanRiseLCM q z := by
  apply Nat.lt_of_not_ge
  intro hc
  apply he
  subst k
  exact h.span_rise_budget hz hs hf hh hd hq
    ((span_rise_lcm_spec (by omega)).mp (Nat.dvd_refl _)) (span_rise_lcm_pos (by omega)) hc ht

end A211384Rounding
#print axioms A211384Rounding.span_rise_lcm_spec
#print axioms A211384Rounding.span_rise_lcm_pos
#print axioms A211384Rounding.span_rise_lcm_dvd
#print axioms A211384Rounding.Peak.span_rise_lcm
