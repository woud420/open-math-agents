import A211384Track22FiniteOrbitGainRate

/-!
# A root bound on the number of slots unless the earlier modulus occurs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_gain_slots (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : 2≤t) (hp : 16*(t*(2*k+7))^2≤p) (hq : 16*(t*(2*k+7))^2≤q)
    (hg : a (z-1)≤(slots p q z/5)^t) :
    OrbitRecord (z-1) k := by
  have ha := step_base_size (by omega : 26≤z)
  obtain ⟨u,hu,hj,he⟩ := orbit_power_gain (by omega) ht (by omega)
    (h.crossing (by omega)).slots_ge hg
  exact h.orbit_gain_record hz hs hf hu hj (by omega) he hp hq

theorem Peak.orbit_gain_limit (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : 2≤t) (hp : 16*(t*(2*k+7))^2≤p) (hq : 16*(t*(2*k+7))^2≤q)
    (he : OrbitCount (z-1) k) :
    (slots p q z/5)^t<a (z-1) := by
  by_contra! hg
  obtain ⟨d,hd,hle,hk,_⟩ := h.orbit_gain_slots hz hs hf ht hp hq hg
  exact not_lt_of_ge (he d hd hle) hk

theorem Peak.orbit_gain_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ht : 2≤t) (hp : 16*(t*(2*k+7))^2≤p) (hq : 16*(t*(2*k+7))^2≤q)
    (hg : a (z-1)≤(slots p q z/5)^t)
    (he : ¬OrbitRecord (z-1) k) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.orbit_gain_slots hz hs hf ht hp hq hg)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_gain_slots
#print axioms A211384Rounding.Peak.orbit_gain_limit
#print axioms A211384Rounding.Peak.orbit_gain_descent
