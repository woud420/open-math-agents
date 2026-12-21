import A211384Track22FiniteOrbitRequired
import A211384Track22FiniteCofaceSlowAll
import A211384Track22OrbitGain

/-!
# A large nearby modulus from repeated losses at arbitrary slot counts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_gain_record (hw : 26≤w)
    (hu : a w^(2*k+8)<a (3*w)) : OrbitRecord w k := by
  apply orbit_record_select hw
  apply orbit_record_fee (by omega) (by omega) (Nat.le_self_pow (by omega) _)
  apply Nat.lt_of_le_of_lt _ hu
  have h₀ := above (by omega : 1<w)
  have h₁ := Nat.le_self_pow (by omega : 2*k+6≠0) (a w)
  have h₂ := Nat.mul_le_mul_right (a w^(2*k+6)) (by omega : 3*w-w+1≤3*a w)
  rw [Nat.succ_mul] at h₂
  rw [show 2*k+8=2+(2*k+6) by omega,Nat.pow_add (a w) 2,Nat.pow_two]
  exact le_trans (by omega : _≤3*a w*a w^(2*k+6))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem Peak.orbit_gain_record (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : 2≤u) (hj : u≤slots p q z)
    (ht : 0<t)
    (hg : a (z-1)*((a (z-1)+1+3*u)*multiplier (p*q*z))^t≤
      (u*a (z-1)*slots p q z)^t)
    (hp : 16*(t*(2*k+7))^2≤p) (hq : 16*(t*(2*k+7))^2≤q) :
    OrbitRecord (z-1) k := by
  have he := Nat.le_mul_of_pos_left (2*k+7) ht
  have hl := Nat.le_self_pow (by decide : (2:Nat)≠0) (t*(2*k+7))
  have ha := h.slow_all hz hs hf (by omega : 0<t*(2*k+7)) (by omega)
    (by omega) hp hq hu hj
  have hm := above (by omega : 1<z-1)
  exact A211384Rounding.orbit_gain_record (by omega)
    (orbit_gain (orbit_gain_rate (by omega) hu) hg ha)

end A211384Rounding
#print axioms A211384Rounding.orbit_gain_record
#print axioms A211384Rounding.Peak.orbit_gain_record
