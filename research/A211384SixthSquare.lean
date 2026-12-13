import Mathlib

/-!
# Square quotients on the two sides of the multiplier

If U=YH+1 and V=(Y+1)H+1 and the quotients at H−1,H+1
are squares C²,D², respectively, then

   (C−D)²+(C+D)² = 2H ((C−D)(C+D)+1).

Vieta descent identifies 2H with the square of gcd(C−D,C+D).
Since C,D are coprime, H must equal two. This includes sixth powers.
-/

namespace A211384Sixth
set_option maxHeartbeats 1400000

theorem descent (k x y : ℕ) (hk : 0 < k) (hxy : x ≤ y)
    (he : x^2+y^2=k*(x*y+1)) :
    k = (Nat.gcd x y)^2 := by
  rcases Nat.eq_zero_or_pos x with hx|hx
  · subst x
    simpa using he.symm
  have hy : y ≤ k*x := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right y (show k*x+1 ≤ y by omega)
    have h₀ := Nat.le_mul_of_pos_right k hx
    nlinarith only [hh,h₀,he,hn,sq_nonneg x]
  let z := k*x-y
  have hz : y+z=k*x := Nat.add_sub_of_le hy
  have hv : y*z+k=x^2 := by
    have ht := congrArg (fun n => y*n) hz
    nlinarith only [ht,he]
  have hlt : z < x := by
    by_contra! hn
    have hh := Nat.mul_le_mul hxy hn
    rw [sq] at hv
    omega
  have he' : z^2+x^2=k*(z*x+1) := by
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
  exact descent k z x hk hlt.le he'
termination_by x
decreasing_by exact hlt

theorem square {Y H C D : ℕ} (hh : 1 < H)
    (hu : Y*H+1=(H-1)*C^2) (hv : (Y+1)*H+1=(H+1)*D^2) :
    H=2 := by
  have he : H*(C^2+1) = (H+1)*D^2+C^2 := by
    have ht : (H-1)*C^2+C^2=H*C^2 := by
      rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    nlinarith only [ht,hu,hv]
  have hc : 0 < C := by
    by_contra! hn
    rw [show C=0 by omega] at hu
    simp at hu
  have hcd : D ≤ C := by
    by_contra! hn
    have ht' := Nat.mul_le_mul_left H (show C^2+1 ≤ D^2 from Nat.pow_lt_pow_left hn (by decide))
    have hd := Nat.one_le_pow 2 D (by omega)
    rw [add_mul,one_mul] at he
    omega
  have xd : (C-D)^2+(C+D)^2=2*H*((C-D)*(C+D)+1) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hcd
    rw [hz,Nat.add_sub_cancel_left]
    rw [hz] at he
    nlinarith only [he]
  have hs := descent (2*H) (C-D) (C+D) (by omega) (by omega) xd
  have hcop : C.Coprime D := by
    apply Nat.coprime_of_dvd
    intro r hr h₁ h₂
    have h₃ : r ∣ Y*H+1 := by rw [hu]; exact dvd_mul_of_dvd_right (dvd_pow h₁ (by decide : 2≠0)) _
    have h₄ : r ∣ (Y+1)*H+1 := by rw [hv]; exact dvd_mul_of_dvd_right (dvd_pow h₂ (by decide : 2≠0)) _
    rw [add_mul,one_mul,add_right_comm] at h₄
    have h₅ := (Nat.dvd_add_right h₃).mp h₄
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h₅ Y)).mp h₃)
  let g := Nat.gcd (C-D) (C+D)
  have h₁ : g ∣ 2*C := by
    rw [show 2*C=(C-D)+(C+D) by omega]
    exact dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₂ : g ∣ 2*D := by
    rw [show 2*D=(C+D)-(C-D) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have h₃ := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] at h₃
  have h₄ := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide : 0 < 2) h₃) 2
  change 2*H=g^2 at hs
  norm_num at h₄
  omega

end A211384Sixth
