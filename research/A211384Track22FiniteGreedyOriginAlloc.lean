import A211384Track22FiniteGreedyOriginRise

/-!
# Accounting for the retained exponent in each shifted denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_alloc_one {a₀ : Nat} (hu : 0<u) (hx : 0<x) (hd : u∣a₀*x)
    (ht : IsPrime t) (hh : t^(n+k)∣residual u m) (hn : ¬t^(n+1)∣a₀) :
    t^k∣residual x m := by
  apply corner_split_power ht _ hn
  apply Nat.dvd_trans hh
  apply (residual_spec hu).mpr
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans hd (Nat.mul_dvd_mul_left _ ((residual_spec hx).mp (Nat.dvd_refl _)))

theorem origin_alloc_two {a₀ b₀ : Nat} (hu : 0<u) (hx : 0<x) (hb : 0<b₀)
    (hd : u∣a₀*b₀*x) (ht : IsPrime t) (hh : t^(n+(n+k))∣residual u m)
    (hn : ¬t^(n+1)∣a₀) (hn' : ¬t^(n+1)∣b₀) :
    t^k∣residual x m := by
  rw [Nat.mul_assoc] at hd
  exact origin_alloc_one (Nat.mul_pos hb hx) hx (Nat.dvd_refl _) ht
    (origin_alloc_one hu (Nat.mul_pos hb hx) hd ht hh hn) hn'

theorem origin_alloc_shared (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hd : t∣originJoint p q z (originPaid p q z) i j) :
    t∣residual (cornerRaw p q z i j) (multiplier (p*q*z)) ∧ t∣lossDiv p q z ∧
      t∣cornerNew p q z i j ∧ t∣multiplier (p*i) ∧ t∣multiplier (q*j) := by
  have hd' := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  have hv := corner_raw_need hp hq hz hi hj
  have he := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
  have hg := Nat.dvd_trans he (corner_charge hp hq hi.1 hj.1)
  rw [originPaid,origin_paid_same hv] at hd'
  exact ⟨hd',corner_edge hp hq hz hv hd',he,Nat.dvd_trans hg (Nat.gcd_dvd_left ..),
    Nat.dvd_trans hg (Nat.gcd_dvd_right ..)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_alloc_one
#print axioms A211384Rounding.origin_alloc_two
#print axioms A211384Rounding.origin_alloc_shared
