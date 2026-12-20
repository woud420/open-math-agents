import A211384Track22FiniteGreedyOriginRecovery

/-!
# Separate the final payment from the remaining quotient denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_route (hs : 0<s) (hu : u∣s) (hb : ¬u∣b*b) (m : Nat) :
    ∃ c, 0<c ∧ c∣u ∧ ¬c∣b ∧ (c∣m ∨ c∣residual s m) := by
  have hx := Nat.pos_of_dvd_of_pos hu hs
  by_cases hh : Nat.gcd u m∣b
  · refine ⟨residual u m,Nat.pos_of_dvd_of_pos (residual_dvd ..) hx,residual_dvd ..,?_,
      Or.inr (corner_strip_pair hs hx hu)⟩
    intro hv
    exact hb (by simpa only [residual_mul] using Nat.mul_dvd_mul hv hh)
  exact ⟨Nat.gcd u m,Nat.gcd_pos_of_pos_left _ hx,Nat.gcd_dvd_left ..,hh,
    Or.inl (Nat.gcd_dvd_right ..)⟩

def OriginEither (p q z b c : Nat) :=
  c∣lossDiv p q z ∨ (c∣multiplier (p*q*z) ∧ b*a (p*q*z)≤(b+1)*a (p*q*z-1))

theorem origin_route_power (hp : 3≤p) (hq : 3≤q) (hz : 0<z)
    (hu : u∣requirement p q z) (hb : ¬u∣Nat.lcmUpto b*Nat.lcmUpto b) :
    ∃ t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣u ∧ OriginEither p q z b (t^n) := by
  have hl := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have hk := Nat.le_mul_of_pos_right (p*q) hz
  obtain ⟨c,hc,hd,he,hv⟩ := origin_route (requirement_pos (by omega) (by omega) hz)
    hu hb (multiplier (p*q*z))
  obtain ⟨t,n,ht,hn,hg,hw⟩ := origin_prime hc he
  refine ⟨t,n,ht,hn,hg,Nat.dvd_trans hw hd,?_⟩
  rcases hv with hv|hv
  · have hx := Nat.dvd_trans hw hv
    exact Or.inr ⟨hx,shift_mult_le (by omega)
      (lt_of_lt_of_le hg (Nat.le_of_dvd (mul_pos_of_step (by omega)) hx))⟩
  exact Or.inl (by rw [need_greedy (by omega) (by omega) hz];exact Nat.dvd_trans hw hv)

end A211384Rounding
#print axioms A211384Rounding.origin_route
#print axioms A211384Rounding.origin_route_power
