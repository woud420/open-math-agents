import Mathlib.Tactic

/-!
# A fourth power close to the upper size limit

Write E=y² and D V=(H+1)n y³. Reduction modulo E−1 gives
m(E−1)=(H+1)(ny−D). Modulo H the eliminant contains
only small coefficients, unless n=D.
-/

namespace A211384ABC.Fourth
set_option maxHeartbeats 3000000

variable {H N m n D y X K : ℕ}

private theorem small (hn : 100≤N) (hH : N^7≤H)
    (hd : 0<D) (hd' : D≤N) (hn' : 0<n) (hn₁ : n≤N)
    (hm : 0<m) (hm' : m≤N)
    (h₁ : (n:ZMod H)*y^3=D)
    (h₂ : (m:ZMod H)*(y^2-1)=n*y-D) :
    n=D := by
  by_contra hne
  have h₃ : ((n:ZMod H)*y+m)*(y^2-1)=0 := by linear_combination h₁+h₂
  have h₄ : ((n:ZMod H)*y+m)*(D^2-n^2)=0 := by
    linear_combination ((n:ZMod H)*y+m)*(-(D:ZMod H)-n*y^3)*h₁+
      (n:ZMod H)^2*(y^4+y^2+1)*h₃
  have h₅ : ((D:ZMod H)^2-n^2)*(D*n^2+m^3)=0 := by
    linear_combination -((D:ZMod H)^2-n^2)*n^2*h₁+
      ((n:ZMod H)^2*y^2-n*y*m+m^2)*h₄
  have h₆ : (H:ℤ) ∣ ((D:ℤ)^2-n^2)*(D*n^2+m^3) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    exact h₅
  have hz : ((D:ℤ)^2-n^2)*(D*n^2+m^3)≠0 := by
    have hz' : (D:ℤ)^2-(n:ℤ)^2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by omega) (by omega)
    exact mul_ne_zero hz' (by positivity)
  have h₇ := Int.natAbs_le_of_dvd_ne_zero h₆ hz
  rw [Int.natAbs_natCast,Int.natAbs_mul,
    show (D:ℤ)*n^2+m^3=(↑(D*n^2+m^3:ℕ):ℤ) by push_cast;rfl,Int.natAbs_natCast] at h₇
  have h₈ : ((D:ℤ)^2-n^2).natAbs ≤ N^2 := by
    have := Nat.pow_le_pow_left hd' 2
    have := Nat.pow_le_pow_left hn₁ 2
    rw [← Int.natCast_pow,← Int.natCast_pow]
    omega
  have h₁₀ : H ≤ N^6 := calc
    _ ≤ _ := h₇
    _ ≤ N^2*(N*N^2+N^3) := by gcongr
    _ = 2*N^5 := by ring
    _ ≤ N*N^5 := by gcongr;omega
    _ = N^6 := by ring
  exact (Nat.pow_lt_pow_right (show 1<N by omega) (by decide : 6<7)).not_ge
    (hH.trans h₁₀)


private theorem extreme (hn : 100≤N) (hH : N^7≤H)
    (hd : 0<D) (hd' : D≤N) (hm : 0<m) (hm' : m≤N)
    (hy : 1<y) (hmod : H-1 ∣ D*X)
    (hv : X*H+1=(H+1)*y^3)
    (he : m*(y^2-1)=(H+1)*(D*y-D)) : False := by
  have h₀ : 100*N<H-1 := by
    have h₁ := (Nat.pow_le_pow_right (show 0<N by omega) (by decide : 3≤7)).trans hH
    have h₂ : 10000≤N^2 := Nat.pow_le_pow_left hn 2
    nlinarith only [h₁, Nat.mul_le_mul_right N h₂,hn, Nat.sub_add_cancel (show 1≤H by
      exact (Nat.one_le_pow _ _ (by omega : 0<N)).trans hH)]
  have h₁ : m*(y+1)=(H+1)*D := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<y-1 by omega)
    rw [mul_assoc,←show y^2-1=(y+1)*(y-1) by simpa using Nat.pow_two_sub_pow_two y 1,
      he,mul_assoc,Nat.mul_sub D,mul_one]
  have h₂ := congrArg (fun z : ℕ => (z:ZMod H)) h₁
  have h₃ := congrArg (fun z : ℕ => (z:ZMod H)) hv
  push_cast at h₂ h₃
  simp only [ZMod.natCast_self,mul_zero,zero_add,one_mul] at h₂ h₃
  have h₄ : (H:ℤ) ∣ ((D:ℤ)-m)^3-m^3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [show (D:ZMod H)-m=m*y by linear_combination -h₂,mul_pow,←h₃,mul_one,sub_self]
  have h₅ : ((D:ℤ)-m)^3-m^3=0 := by
    by_contra hz
    have h₆ := Int.natAbs_le_of_dvd_ne_zero h₄ hz
    have h₇ : ((D:ℤ)-m).natAbs≤N := by omega
    have h₈ := Int.natAbs_sub_le (((D:ℤ)-m)^3) ((m:ℤ)^3)
    rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at h₈
    have h₉ := h₈.trans (Nat.add_le_add (Nat.pow_le_pow_left h₇ 3)
      (Nat.pow_le_pow_left hm' 3))
    have h₁₀ : N^4<H := (Nat.pow_lt_pow_right (show 1<N by omega) (by decide : 4<7)).trans_le hH
    have h₁₁ := Nat.mul_le_mul_right (N^3) (show 2≤N by omega)
    rw [←pow_succ'] at h₁₁
    change 2*N^3 ≤ N^4 at h₁₁
    omega
  have h₆ : D=m+m := by
    have h₇ := (show Odd 3 by decide).pow_injective (sub_eq_zero.mp h₅)
    omega
  rw [h₆,←two_mul,mul_comm 2,mul_left_comm] at h₁
  have h₇ := Nat.eq_of_mul_eq_mul_left hm h₁
  have hy' : y=2*H+1 := by omega
  have h₈ : H-1 ∣ D*53 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have hv' := congrArg (fun z : ℕ => (z:ZMod (H-1))) hv
    have hH' : (H:ZMod (H-1))=1 := by
      have h := congrArg (fun z : ℕ => (z:ZMod (H-1))) (show H=H-1+1 by omega)
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] at h
      exact h
    rw [hy'] at hv'
    push_cast at hv' ⊢
    rw [hH'] at hv'
    have hx := (ZMod.natCast_eq_zero_iff ..).mpr hmod
    rw [Nat.cast_mul] at hx
    linear_combination hx-(D:ZMod (H-1))*hv'
  have := Nat.le_of_dvd (by positivity : 0<D*53) h₈
  omega

theorem eliminate (hn : 100≤N) (hH : N^7≤H)
    (hd : 0<D) (hd' : D≤N) (hn' : 0<n) (hn₁ : n≤N)
    (hm : 0<m) (hm' : m≤N)
    (hy : 1<y) (hmod : H-1 ∣ D*X)
    (hv : D*(X*H+1)=(H+1)*n*y^3)
    (he : m*(y^2-1)=(H+1)*(n*y-D)) (hny : D<n*y) : False := by
  have h₁ := congrArg (fun z : ℕ => (z:ZMod H)) hv
  have h₂ := congrArg (fun z : ℕ => (z:ZMod H)) he
  push_cast [Nat.cast_sub hny.le, Nat.cast_sub (show 1≤y^2 by exact Nat.one_le_pow _ _ (by omega))] at h₁ h₂
  simp only [ZMod.natCast_self,mul_zero,zero_add,one_mul,mul_one] at h₁ h₂
  have h := small hn hH hd hd' hn' hn₁ hm hm' h₁.symm h₂
  subst n
  rw [mul_comm (H+1) D,mul_assoc] at hv
  exact extreme hn hH hd hd' hm hm' hy hmod (Nat.eq_of_mul_eq_mul_left hd hv) he

#print axioms eliminate

end A211384ABC.Fourth
