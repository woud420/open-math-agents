import A211384Track22FinitePowerBalanceDifference

/-!
# A second divisibility for the intrinsic difference

Put T=YH−vk. From Y(HD−k)=T(kX+D) and X=Y+1,
we get Y∣T(k+D). More strongly Yg∣T(k+D) whenever g
divides k and D. If T>0 then gYk<(HD−k)(k+D).
-/

namespace A211384Rounding.PowerLoss

variable {X Y H c u v k D g : ℕ}

theorem Balance.cancel (b : Balance X Y H c u v k D)
    (hg : g ∣ k) (hd : g ∣ D) :
    Y*g ∣ (Y*H-v*k)*(k+D) := by
  have h₁ : Y*g ∣ Y*(H*D-k) :=
    Nat.mul_dvd_mul_left _ (Nat.dvd_sub (dvd_mul_of_dvd_right hd H) hg)
  rw [b.surplus,b.step,Nat.mul_add k,Nat.mul_one,Nat.add_assoc,
    Nat.mul_add (Y*H-v*k)] at h₁
  have hh : Y*g ∣ (Y*H-v*k)*(k*Y) :=
    dvd_mul_of_dvd_right (by rw [Nat.mul_comm k];exact Nat.mul_dvd_mul_left Y hg) _
  exact (Nat.dvd_add_right hh).mp h₁

theorem Balance.cancel_bound (b : Balance X Y H c u v k D)
    (hg : g ∣ k) (hd : g ∣ D) (hs : v*k < Y*H) :
    Y*g*k < (H*D-k)*(k+D) := by
  have hk := b.positives.2.1
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hs)
    (by omega : 0 < k+D)) (b.cancel hg hd)
  have h₂ := Nat.mul_lt_mul_of_pos_right (b.positive_gap hs) (by omega : 0 < k+D)
  refine (Nat.mul_le_mul_right k h₁).trans_lt ?_
  rwa [Nat.mul_comm _ k,← Nat.mul_assoc]

theorem Balance.square (b : Balance X Y 1 c u v k D)
    (hg : g ∣ k) (hd : g ∣ D) (hs : v*k < Y*1) :
    k^2 + Y*g*k < D^2 := by
  have h := b.cancel_bound hg hd hs
  rw [Nat.one_mul] at h
  have h₁ : k < D := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul] at h
    omega
  have h₂ : (D-k)*(k+D)+k^2 = D^2 := by
    rw [Nat.mul_comm,Nat.add_comm k,← Nat.pow_two_sub_pow_two,
      Nat.sub_add_cancel (Nat.pow_le_pow_left h₁.le 2)]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Balance.cancel_bound
#print axioms A211384Rounding.PowerLoss.Balance.square
