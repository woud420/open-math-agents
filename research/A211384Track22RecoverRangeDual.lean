import A211384Track22RecoverRangeIdentity

/-!
# One rounded step forward and one backward give equivalent bounds
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem scan_dvd (hv : modulus i ∣ v) (n k : ℕ) :
    modulus (i+k) ∣ scan n i v k := by
  cases k with
  | zero => exact hv
  | succ k =>
    rw [scan,← Nat.add_assoc i k 1]
    exact dvd_mul_left _ _

theorem reverse_step (n i : ℕ) (hv : modulus i ∣ v) (hp : 0 < v)
    (hu : modulus (i+1) ∣ u) :
    ((v+(fee n (i+1)-1))/modulus (i+1)+1)*modulus (i+1) ≤ u ↔
    v ≤ backStep n i u := by
  have hf := fee_pos n (i+1)
  have h₁ : ((v+(fee n (i+1)-1))/modulus (i+1)+1)*modulus (i+1) ≤ u ↔
      v+fee n (i+1) ≤ u := by
    obtain ⟨r,hr⟩ := hu
    rw [hr,Nat.mul_comm (modulus (i+1)) r, Nat.mul_le_mul_right_iff (modulus_pos _)]
    change (v+(fee n (i+1)-1))/modulus (i+1) < r ↔ _
    rw [Nat.div_lt_iff_lt_mul (modulus_pos _)]
    omega
  rw [h₁]
  unfold backStep
  constructor
  · intro h
    have hh := Nat.mul_le_mul_right (modulus i)
      (Nat.div_le_div_right (c:=modulus i) (show v ≤ u-fee n (i+1) by omega))
    rwa [Nat.div_mul_cancel hv] at hh
  intro h
  have h₃ := Nat.div_mul_le_self (u-fee n (i+1)) (modulus i)
  omega

theorem rewind_first (n i u k : ℕ) :
    rewind n (i+1) u (k+1) = rewind n i (backStep n i u) k := by
  induction k with
  | zero => simp [rewind]
  | succ k ih =>
    rw [rewind,ih,show i+1-(k+1+1)=i-(k+1) by omega]
    rfl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scan_dvd
#print axioms A211384Rounding.LastFall.reverse_step
#print axioms A211384Rounding.LastFall.rewind_first
