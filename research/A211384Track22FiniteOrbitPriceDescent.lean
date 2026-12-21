import A211384Track22FiniteOrbitGainSlots
import A211384Track22OrbitPrice

/-!
# Descent from either orientation of a missing or oversized exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_price_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hp : 60≤p) (hq : 60≤q)
    (hb : 0<b) (hj : 5*b≤slots p q z) (hy : 5*b≤a (z-1))
    (he : OrbitDemand p q z b → ¬OrbitPrice q z b)
    (hl : OrbitDemand q p z b → ¬OrbitPrice p z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.orbit_demand_price_either hz hs hf hp hq hb hj hy with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact he hu hv
  exact hl hu hv

theorem OrbitPrice.forced (h : OrbitPrice q z b) (hd : OrbitDemand p q z b)
    (he : z=r*x) (hr : 1<r) (hx : 0<x) (hz : 27≤z)
    (hb : 0<b) (ht : q*x≤2^t*(z-1))
    (hp : 2*(2+i)≤p) (hq : 4*((2+i)*(2+i))*r≤q) :
    b^(i+1)*Nat.gcd (a (q*x)) (a z)*(b*a (z-1))^t<
      a (3*(z-1))^t*a (z-1) := by
  have ha := (hd r x he hr hx).1 i hp hq
  apply Nat.lt_of_lt_of_le _ (h r x he hr t ht)
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha
    (Nat.gcd_pos_of_pos_right _ (positive (by omega : 0<z))))
    (Nat.pow_pos (Nat.mul_pos hb (positive (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_price_descent
#print axioms A211384Rounding.OrbitPrice.forced
