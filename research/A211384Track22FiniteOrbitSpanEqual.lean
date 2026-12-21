import A211384Track22FiniteOrbitSpanUse

/-!
# Equal sides supply the short pair with no condition on the top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_span_equal (h : Peak p p (2*x)) (hz : 27≤(2*x))
    (hs : (test p p (2*x)).oneSided (a ((2*x)-1)+2)) (hf : (test p p (2*x)).fits (a ((2*x)-1)+2))
    (hh : a ((2*x)-1)<2*(slots p p (2*x)+1))
    (hx : 1296^2≤x) (hk : 1<k) (hl : Nat.log 2 x<k*k) : OrbitPair x k := by
  have hp := h.pair.left.large
  have hn := Nat.le_mul_of_pos_left (2*x) (Nat.mul_pos (by omega : 0<p) (by omega : 0<p))
  have hs' := (h.high_slot (by omega) hs hf hh).2.1
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hu := h.equal_cube hz hs hf hh
  rw [←ha] at hu
  have ht : 1296≤x.sqrt := Nat.le_sqrt.mpr hx
  have hh' := above (by omega : 1<x.sqrt)
  have hc : 36^k≤a x.sqrt^(k-1) := by
    apply le_trans (b:=36^(2*(k-1))) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  exact h.before.orbit_span_close hn (by omega) ha hs' hk hl hc hu

theorem Peak.orbit_span_equal_descent (h : Peak p p (2*x)) (hz : 27≤(2*x))
    (hc : ¬Nat.Prime (2*x))
    (hs : (test p p (2*x)).oneSided (a ((2*x)-1)+2))
    (hh : a ((2*x)-1)<2*(slots p p (2*x)+1))
    (hx : 1296^2≤x) (hk : 1<k) (hl : Nat.log 2 x<k*k)
    (hi : 2≤ i) (hp : 32*(4*i)^2≤p) (hw : 8*(4*i)≤2*x-1) (hb : 192*2^k*i≤p)
    (ht : trimFuel p (2*x) x<a (2*x-1)^(i-2)*Nat.gcd (a (p*x)) (a (2*x))) :
    FailedComposite p p (2*x) ∧ Earlier (p*p*(2*x)) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_span_use hz hs hf hh hi hp hp hw hb (h.orbit_span_equal hz hs hf hh hx hk hl)) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_span_equal
#print axioms A211384Rounding.Peak.orbit_span_equal_descent
