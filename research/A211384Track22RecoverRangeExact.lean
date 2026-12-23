import A211384Track22RecoverRangeBridge

/-!
# An exact criterion for when the backward pass recovers the actual term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem floor_equal (hm : 0 < d) (hd : d ∣ v) (hu : v ≤ u) :
    u/d*d=v ↔ u < v+d := by
  obtain ⟨k,rfl⟩ := hd
  have hh := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm];exact hu : k*d ≤ u)
  rw [Nat.mul_comm d k]
  constructor
  · intro he
    have hl := Nat.eq_of_mul_eq_mul_right hm he
    rw [←hl,←Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  intro he
  rw [←Nat.succ_mul] at he
  have hg := (Nat.div_lt_iff_lt_mul hm).mpr he
  rw [show u/d=k by omega]

theorem back_exact (he : ¬ Earlier n) (ht : 3+k+1 ≤ t) (hu : a t ≤ u) :
    rewind n t u (k+1) = a (t-(k+1)) ↔
      rewind n t u k < a (t-(k+1))+modulus (t-(k+1))+fee n (t-(k+1)+1) := by
  have hh := rewind_upper he (by omega : 3+k ≤ t) hu
  rw [show t-k=t-(k+1)+1 by omega] at hh
  have hg := fee_bound he (t-(k+1))
  rw [rewind,backStep,floor_equal (modulus_pos _)
    (modulus_dvd (by omega : 3 ≤ t-(k+1))) (by omega)]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.floor_equal
#print axioms A211384Rounding.LastFall.back_exact
