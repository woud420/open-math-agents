import A211384Track22FiniteOrbitRangeMeet

/-!
# Descent from failure of a single amplified multiplier test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range_twin (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2))
    (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : IsPrime r) (ht : IsPrime s) (hl : r<s) (hm : 3*s≤p)
    (hi : 0< i) (hp : 24*(i*i)≤p)
    (hc : p≤x) (he : OriginTriangleFit p r s)
    (hb : (Nat.lcmUpto b^((p*p*x).log2+2))^2≤a (r*s*x-1)^(3*i+2)) :
    OriginTriangleTwin p r s x b := by
  have hs' := ht.large
  have hp' := h.pair.left.large
  apply orbit_range_meet h.pair.left hr ht hl (by omega) (by omega)
  apply Nat.lt_of_not_ge
  intro hu
  exact not_lt_of_ge (le_trans (Nat.pow_le_pow_left hu _) hb)
    (h.orbit_range_top hz hs hf hh hr.large hl hm hi hp hc he)

theorem Peak.orbit_range_descent (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2))
    (hn : ¬Nat.Prime (r*s*x))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : IsPrime r) (ht : IsPrime s) (hl : r<s) (hm : 3*s≤p)
    (hi : 0< i) (hp : 24*(i*i)≤p)
    (hc : p≤x) (he : OriginTriangleFit p r s)
    (hb : (Nat.lcmUpto b^((p*p*x).log2+2))^2≤a (r*s*x-1)^(3*i+2))
    (hu : ¬OriginTriangleTwin p r s x b) :
    FailedComposite p p (r*s*x) ∧ Earlier (p*p*(r*s*x)) :=
  h.test_descent (by omega) hn fun hf=>hu (h.orbit_range_twin hz hs hf hh
    hr ht hl hm hi hp hc he hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range_twin
#print axioms A211384Rounding.Peak.orbit_range_descent
