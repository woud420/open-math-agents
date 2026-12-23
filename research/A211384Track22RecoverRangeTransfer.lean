import A211384Track22RecoverRangeDual

/-!
# A duality for any interval of the greedy recurrence
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem scan_iff_rewind (hv : modulus i ∣ v) (hp : 0 < v)
    (hu : modulus (i+k) ∣ u) (n : ℕ) :
    scan n i v k ≤ u ↔ v ≤ rewind n (i+k) u k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc i k 1] at hu
    have hs := scan_min n i v k
    have hd : modulus (i+k) ∣ backStep n (i+k) u := dvd_mul_left _ _
    rw [scan,← Nat.add_assoc i k 1,rewind_first,reverse_step _ _ (scan_dvd hv n k)
      (by omega) hu,ih hd]

theorem scan_floor_end (hv : modulus i ∣ v) (hp : 0 < v) (n u k : ℕ) :
    scan n i v k ≤ u ↔
      v ≤ rewind n (i+k) (u/modulus (i+k)*modulus (i+k)) k := by
  rw [←scan_iff_rewind hv hp (dvd_mul_left _ _)]
  constructor
  · intro h
    have hh := Nat.mul_le_mul_right (modulus (i+k))
      (Nat.div_le_div_right (c:=modulus (i+k)) h)
    rwa [Nat.div_mul_cancel (scan_dvd hv n k)] at hh
  intro h
  exact h.trans (Nat.div_mul_le_self _ _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scan_iff_rewind
#print axioms A211384Rounding.LastFall.scan_floor_end
