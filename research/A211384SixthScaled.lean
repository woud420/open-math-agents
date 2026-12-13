import A211384SixthSquare

/-!
# A common denominator for square classes

Suppose a positive integer N makes both N U/(H−1) and N V/(H+1)
integer squares. Then either H=2 or H<N². Since N need not be a
square, the estimate also handles a common squarefree coefficient.
-/

namespace A211384Sixth
set_option maxHeartbeats 1800000

private theorem negative {k x y N : ℕ} (hx : 0 < x) (hy : 0 < y)
    (_hk : 0 < k) (he : x^2+y^2+k*(x*y)=k*N) :
    k < 2*N^2 := by
  have h₀ : x*y < N := Nat.lt_of_mul_lt_mul_left
    (show k*(x*y) < k*N by have := Nat.one_le_pow 2 x hx; omega)
  have h₁ := (Nat.le_mul_of_pos_right x hy).trans_lt h₀
  have h₂ := (Nat.le_mul_of_pos_left y hx).trans_lt h₀
  have h₃ := Nat.mul_le_mul_left k (show x*y+1 ≤ N by omega)
  rw [mul_add,mul_one] at h₃
  have h₄ := Nat.pow_lt_pow_left h₁ (by decide : 2 ≠ 0)
  have h₅ := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  omega

theorem descent_scaled (k x y N : ℕ) (hN : 0 < N) (hk : 0 < k) (hxy : x ≤ y)
    (he : x^2+y^2=k*(x*y+N)) :
    k*N = (Nat.gcd x y)^2 ∨ k < 2*N^2 := by
  rcases Nat.eq_zero_or_pos x with hx|hx
  · subst x
    left;simpa using he.symm
  by_cases hy : y ≤ k*x
  · let z := k*x-y
    have hz : y+z=k*x := Nat.add_sub_of_le hy
    have hv : y*z+k*N=x^2 := by
      have ht := congrArg (fun n => y*n) hz
      nlinarith only [ht,he]
    have hlt : z < x := by
      by_contra! hn
      have hh := Nat.mul_le_mul hxy hn
      rw [sq] at hv
      have := Nat.mul_pos hk hN
      omega
    have he' : z^2+x^2=k*(z*x+N) := by
      rw [← hv]
      have ht := congrArg (fun n => z*n) hz
      nlinarith only [ht]
    have hg : Nat.gcd z x = Nat.gcd x y := by
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd (Nat.gcd_dvd_right ..)
        exact (Nat.dvd_add_left (Nat.gcd_dvd_left z x)).mp
          (by rw [hz]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
      apply Nat.dvd_gcd _ (Nat.gcd_dvd_left ..)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right x y)).mp
        (by rw [hz]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
    rw [← hg]
    exact descent_scaled k z x N hN hk hlt.le he'
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show k*x ≤ y by omega)
  right
  apply negative hx (show 0 < z by omega) hk
  rw [hz] at he
  nlinarith only [he]
termination_by x
decreasing_by exact hlt

private theorem common {Y H N C D g : ℕ} (hN : 0 < N)
    (hu : N*(Y*H+1)=(H-1)*C^2) (hv : N*((Y+1)*H+1)=(H+1)*D^2)
    (hc : g ∣ 2*C) (hd : g ∣ 2*D) :
    g^2 ≤ 4*N := by
  have h₁ : g^2 ∣ 4*N*(Y*H+1) := by
    rw [mul_assoc,hu,show 4*((H-1)*C^2) = (H-1)*(2*C)^2 by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc 2) _
  have h₂ : g^2 ∣ 4*N*((Y+1)*H+1) := by
    rw [mul_assoc,hv,show 4*((H+1)*D^2) = (H+1)*(2*D)^2 by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  rw [add_mul,one_mul,add_right_comm,mul_add] at h₂
  have h₃ := (Nat.dvd_add_right h₁).mp h₂
  rw [mul_add,mul_one,mul_comm Y,← mul_assoc (4*N)] at h₁
  have h₄ : g^2 ∣ 4*N := (Nat.dvd_add_right (dvd_mul_of_dvd_left h₃ Y)).mp h₁
  exact Nat.le_of_dvd (by omega) h₄

theorem scaled {Y H N C D : ℕ} (hh : 1 < H) (hN : 0 < N)
    (hu : N*(Y*H+1)=(H-1)*C^2) (hv : N*((Y+1)*H+1)=(H+1)*D^2) :
    H=2 ∨ H<N^2 := by
  have he : H*(C^2+N) = (H+1)*D^2+C^2 := by
    have ht : (H-1)*C^2+C^2=H*C^2 := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    nlinarith only [ht,hu,hv]
  by_cases hcd : D ≤ C
  · have xd : (C-D)^2+(C+D)^2=2*H*((C-D)*(C+D)+N) := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hcd
      rw [hz,Nat.add_sub_cancel_left]
      rw [hz] at he
      nlinarith only [he]
    rcases descent_scaled (2*H) (C-D) (C+D) N hN (by omega) (by omega) xd with hs|hs
    · left
      let g := Nat.gcd (C-D) (C+D)
      have h₁ : g ∣ 2*C := by
        rw [show 2*C=(C-D)+(C+D) by omega]
        exact dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      have h₂ : g ∣ 2*D := by
        rw [show 2*D=(C+D)-(C-D) by omega]
        exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
      have h₃ := Nat.le_of_mul_le_mul_right (hs.le.trans (common hN hu hv h₁ h₂)) hN
      omega
    right;omega
  right
  have h₀ : (D-C)^2+(C+D)^2+2*H*((D-C)*(C+D)) = 2*H*N := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show C ≤ D by omega)
    rw [hz,Nat.add_sub_cancel_left]
    rw [hz] at he
    nlinarith only [he]
  have := negative (by omega) (by omega) (by omega) h₀
  omega

end A211384Sixth
