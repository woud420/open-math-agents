import A211384Track22OriginDrop

/-!
# Testing both preceding quotients at any smaller count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FallsAt (q z m : Nat) :=
  m*Q q z*a (z-1)<(a (z-1)+1+3*m)*Q q (z-1)

theorem Peak.drop_at (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hm : m≤slots p q z) :
    FallsAt p z m ∨ FallsAt q z m := by
  rcases h.area_either hz hs hf hj with hl|hr
  · exact .inr (charge_drop_scale hm (hl.drop h.pair.left.large h.pair.right.large h.base))
  exact .inl (charge_drop_scale (by rwa [slots_swap])
    (hr.drop h.pair.right.large h.pair.left.large h.base))

theorem FallsAt.high (hf : FallsAt q z m) (hh : a (z-1)<2*(m+1)) (hm : 2≤m) :
    Q q z*a (z-1)<6*Q q (z-1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  rw [←Nat.mul_assoc,←Nat.mul_assoc m 6]
  exact Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_right _ (by omega))

theorem FallsAt.small (hf : FallsAt q z m) (hy : 3*m<a (z-1)) :
    m*Q q z<2*Q q (z-1) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.mul_right_comm 2]
  exact Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_right _ (by omega))

theorem Peak.drop_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    Q p z*a (z-1)<6*Q p (z-1) ∨ Q q z*a (z-1)<6*Q q (z-1) := by
  have hy := step_base_size (by omega : 26≤z)
  have hj : 2≤slots p q z := by omega
  exact (h.drop_at hz hs hf hj (Nat.le_refl _)).imp
    (fun ha=>ha.high hh hj) (fun ha=>ha.high hh hj)

end A211384Rounding
#print axioms A211384Rounding.Peak.drop_at
#print axioms A211384Rounding.FallsAt.high
#print axioms A211384Rounding.FallsAt.small
#print axioms A211384Rounding.Peak.drop_high
