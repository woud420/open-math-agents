import A211384Track22FiniteOrbitBinary

/-!
# A threshold for q depending only on the number of large prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_above_threshold (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : (orbitAbove z t).card≤k) (hq : spanGridThreshold k t≤q) :
    6*Q 2 (z-1)≤Q 2 z*a (z-1) := by
  have ha : 1<spanGridCost k := by
    unfold spanGridCost
    have := Nat.pow_pos (n:=k) (by decide : 0<2)
    have := Nat.pow_pos (n:=k) (by decide : 0<3)
    omega
  obtain ⟨B,hb,hb',hv⟩ := orbit_above_vacant (by omega : 0<z) (by omega) ha hl
  apply h.orbit_above_binary hz hs hf hh ht hl hb hv
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' 4)) hq

theorem Peak.orbit_above_other (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : (orbitAbove z t).card≤k) (hq : spanGridThreshold k t≤q) :
    Q q z*a (z-1)<6*Q q (z-1) :=
  (h.drop_high hz hs hf hh).resolve_left
    (Nat.not_lt_of_ge (h.orbit_above_threshold hz hs hf hh ht hl hq))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_above_threshold
#print axioms A211384Rounding.Peak.orbit_above_other
