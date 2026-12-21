import A211384Track22OriginForce
import A211384Track22CofaceWalkFactor
import A211384Track22CofaceSlowFactor

/-!
# Multiplicative drop for a fifth of any available slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_drop_rate (hd : FallsAt p z (5*b)) (hy : 5*b≤a (z-1))
    (ha : 0<a (z-1)) : Q p z*b<Q p (z-1) := by
  unfold FallsAt at hd
  apply Nat.lt_of_mul_lt_mul_right (a:=5*a (z-1))
  have he := Nat.mul_le_mul_right (Q p (z-1))
    (by omega : a (z-1)+1+3*(5*b)≤5*a (z-1))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl :
    Q p z*b*(5*a (z-1))=5*b*Q p z*a (z-1)))
    (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le hd he) (Nat.mul_comm ..))

theorem Peak.orbit_drop_sides (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hj : 5*b≤slots p q z) (hy : 5*b≤a (z-1)) :
    Q p z*b<Q p (z-1) ∨ Q q z*b<Q q (z-1) := by
  have ha := positive (by omega : 0<z-1)
  exact (h.drop_at hz hs hf (by omega) hj).imp
    (fun hd=>orbit_drop_rate hd hy ha) (fun hd=>orbit_drop_rate hd hy ha)

end A211384Rounding
#print axioms A211384Rounding.orbit_drop_rate
#print axioms A211384Rounding.Peak.orbit_drop_sides
