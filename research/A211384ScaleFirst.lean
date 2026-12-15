import A211384ScaleAmplification

/-!
# Excluding the first possible quotient for a composite factor

Suppose n=kp, k−1 divides p−1, k is composite and p is an odd prime.
At a bad n, the multiplier U=a(n)/a(p) is 1 modulo Y=a(k−1).
If U=Y+1, the terms at the indices (k−1)p and k(p−1) force
a(k(p−1))=U a(p−1). The difference from a(kp) is U, divisible by a(k).
Hence a(k)=Y+1. At a least bad n with k≥26 we obtain U≥2Y+1.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p : ℕ}

theorem factor_predecessor (hk : 2≤k) (hp : 3≤p) (he : k-1∣p-1) :
    k-1 ∣ k*p-1 := by
  have := Nat.le_mul_of_pos_left p (show 0<k by omega)
  have h := dvd_add (dvd_mul_right (k-1) p) he
  rw [Nat.sub_mul,one_mul] at h
  rwa [show k*p-1=k*p-p+(p-1) by omega]

theorem first_quotient (hu : Bad (k*p)) (hk : 2≤k) (hp : 3≤p) (hp' : p.Prime)
    (he : k-1∣p-1) (hs : mult k p≤2*a (k-1)) :
    mult k p=a (k-1)+1 := by
  have hd := factor_predecessor hk hp he
  have h₀ := (lifted hk hp'.pos hu hd (dvd_mul_left ..)).1
  have h₁ := Nat.lt_of_sub_pos h₀
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd hd)).add_right 1
  rw [←hu.2.2.2.2,zero_add,mult_eq] at h₂
  have h₃ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd he)).add_right 1
  rw [←OMA.A211384.prime_increment _ hp hp',zero_add] at h₃
  have h₄ := h₃.mul_left (mult k p)
  rw [mul_one] at h₄
  have h₅ := (Nat.modEq_iff_dvd' (show 1≤mult k p by omega)).mp (h₂.symm.trans h₄)
  have h₆ := pos (k-1) (by omega)
  by_contra! h
  have := Nat.le_of_dvd (show 0<mult k p-1-a (k-1) by omega) (Nat.dvd_sub h₅ dvd_rfl)
  omega

theorem first_transfer (hu : Bad (k*p)) (hk : 2≤k) (hp : 3≤p) (hp' : p.Prime)
    (he : k-1∣p-1) (hs : mult k p≤2*a (k-1)) :
    mult k (p-1)=mult k p ∧ a k=a (k-1)+1 := by
  have hm := first_quotient hu hk hp hp' he hs
  have h₀ := OMA.A211384.prime_increment _ hp hp'
  have h₁ : (a (k-1)).Coprime (a p) := by
    rw [h₀]
    exact (show (a (p-1)).Coprime (a (p-1)+1) by simp).of_dvd_left (term_dvd he)
  have h₂ := Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega : 0<k-1) hp'.pos))
    (h₁.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₃ := Nat.le_of_dvd (by omega : 0<p-1) he
  have h₄ := h₂.trans (increasing.monotone (show (k-1)*p≤k*(p-1) by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one];omega))
  have h₅' := increasing (show k*(p-1)<k*p-1 by
    have := Nat.le_mul_of_pos_right k (show 0<p by omega)
    rw [Nat.mul_sub,mul_one];omega)
  have h₅'' := hu.2.2.2.2
  have h₅t : a (k*(p-1))+1<a (k*p) := by omega
  rw [mult_eq k] at h₄
  rw [mult_eq k,mult_eq k p,h₀,mul_add,mul_one] at h₅t
  have h₆ := Nat.mul_lt_mul_of_pos_left (increasing (show p-1<p by omega))
    (pos (k-1) (by omega))
  have h₇ := Nat.lt_of_mul_lt_mul_right (h₆.trans_le h₄)
  have h₈ := increasing.monotone h₃
  have h₉ : mult k (p-1)=mult k p := by
    by_contra! h
    have h₁₀ := Nat.mul_le_mul_right (a (p-1))
      (show mult k p+1≤mult k (p-1) by omega)
    rw [add_mul,one_mul] at h₁₀
    omega
  have h₁₀ := Nat.dvd_sub (term_dvd (dvd_mul_right k p)) (term_dvd (dvd_mul_right k (p-1)))
  rw [mult_eq k p,mult_eq k (p-1),h₉,h₀,mul_add,mul_one,Nat.add_sub_cancel_left] at h₁₀
  have h₁₁ := Nat.le_of_dvd (by omega : 0<mult k p) h₁₀
  have := increasing (show k-1<k by omega)
  exact ⟨h₉,by omega⟩

theorem first_descent (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hs : mult k p≤2*a (k-1)) :
    Bad k ∧ Earlier (k*p) := by
  have h₀ : Bad k :=
    ⟨by omega,hc,by omega,by omega,(first_transfer hu (by omega) hp hp' he hs).2⟩
  have h₁ : k<k*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<k)
  exact ⟨h₀,k,h₁,h₀⟩

end A211384Global
#print axioms A211384Global.first_descent
