import A211384Track22RecoverSmoothSemi

/-!
# Finite obstruction to avoiding both 64 and 729 on support two and three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem smooth_size (hd : cover 2 3 i) (ha : ¬64 ∣ i) (hb : ¬729 ∣ i) :
    i ≤ 32*243 := by
  let u := Nat.findGreatest (fun j => 2^j ∣ i) 6
  let v := Nat.findGreatest (fun j => 3^j ∣ i) 6
  have hu : 2^u ∣ i := Nat.findGreatest_spec (P:=fun j => 2^j ∣ i) (by decide : 0 ≤ 6) (by simp)
  have hv : 3^v ∣ i := Nat.findGreatest_spec (P:=fun j => 3^j ∣ i) (by decide : 0 ≤ 6) (by simp)
  have hu' : u < 6 := by
    have hh : u ≤ 6 := Nat.findGreatest_le _
    by_contra! he
    rw [show u=6 by omega] at hu
    exact ha hu
  have hv' : v < 6 := by
    have hh : v ≤ 6 := Nat.findGreatest_le _
    by_contra! he
    rw [show v=6 by omega] at hv
    exact hb hv
  obtain ⟨k,hk⟩ := (((show Nat.Coprime 2 3 by decide).pow_left u).pow_right v).mul_dvd_of_dvd_of_dvd hu hv
  have hl : k ≤ 1 := by
    by_contra! he
    rcases hd k he (by rw [hk];exact Nat.dvd_mul_left ..) with h|h
    · have hh : 2^(u+1) ∣ i := by
        rw [hk,Nat.pow_succ,Nat.mul_assoc]
        exact Nat.mul_dvd_mul_left _ (h.trans (Nat.dvd_mul_left ..))
      exact Nat.findGreatest_is_greatest (P:=fun j => 2^j ∣ i)
        (by omega : u < u+1) (by omega : u+1 ≤ 6) hh
    have hh : 3^(v+1) ∣ i := by
      rw [hk,Nat.pow_succ,Nat.mul_comm (2^u),Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ (h.trans (Nat.dvd_mul_left ..))
    exact Nat.findGreatest_is_greatest (P:=fun j => 3^j ∣ i)
      (by omega : v < v+1) (by omega : v+1 ≤ 6) hh
  rw [hk]
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ 5)
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : v ≤ 5)
  exact (Nat.mul_le_mul (Nat.mul_le_mul h₀ h₁) hl).trans (by decide)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.smooth_size
