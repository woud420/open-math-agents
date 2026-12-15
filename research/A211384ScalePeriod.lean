import A211384ScaleStride

/-!
# A congruence with the weights inside the gcd

Suppose a bad index lies between factors p and q of its two endpoints.
For U and V the corresponding quotients, compare U a(p−1) and V a(q−1).
Any common divisor H of these weighted terms divides U−1−V G in the
forward orientation when p is prime and G is the increment at q.
After removing the gcd with V, this gives a period for G. Even when the
size estimate for the period fails, the earlier stride tests can force
the weighted difference to be a positive multiple of H.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {n p q U V H k l : ℕ}

def common (p q U V : ℕ) := (U*a (p-1)).gcd (V*a (q-1))

theorem period_dvd (hp : 3≤p) (hp' : p.Prime) (hq : 3≤q)
    (ha : U*a p=V*a q+1) (hH : 0<H) (hd : H∣common p q U V)
    (ht : H∣U-(V+1)) (hUV : V+1≤U) :
    missing H V ∣ a q-a (q-1)-1 := by
  have h₀ := increasing (show q-1<q by omega)
  have h₁ := Nat.mul_le_mul_left V (show a (q-1)+1≤a q by omega)
  rw [mul_add,mul_one] at h₁
  rw [OMA.A211384.prime_increment _ hp hp',mul_add,mul_one] at ha
  have h₂ := dvd_add (hd.trans (Nat.gcd_dvd_left ..)) ht
  have h₃ := Nat.dvd_sub h₂ (hd.trans (Nat.gcd_dvd_right ..))
  apply (lift_iff hH).mp
  rw [Nat.mul_sub,Nat.mul_sub,mul_one]
  rwa [show V*a q-V*a (q-1)-V=U*a (p-1)+(U-(V+1))-V*a (q-1) by omega]

private theorem bad_of_increment (hq : 26≤q) (hc : ¬q.Prime) (hn : q<n)
    (h : a q-a (q-1)≤1) : Bad q ∧ Earlier n := by
  have := increasing (show q-1<q by omega)
  have h₀ : Bad q := ⟨by omega,hc,by omega,by omega,by omega⟩
  exact ⟨h₀,q,hn,h₀⟩

theorem period_descent (hu : Bad n)
    (hp : 3≤p) (hp' : p.Prime) (hq : p<q) (hq' : 26≤q) (hc : ¬q.Prime)
    (hn : q<n) (ha : a n=U*a p) (hb : a (n-1)=V*a q)
    (hH : 0<H) (hd : H∣common p q U V) (ht : H∣U-(V+1))
    (hs : M q ≤ missing H V) : Bad q ∧ Earlier n := by
  have h₀ := hu.2.2.2.2
  rw [ha,hb] at h₀
  have h₁ := Nat.mul_le_mul_left V (increasing hq).le
  have h₂ := period_dvd hp hp' (by omega : 3≤q) h₀ hH hd ht
    (Nat.lt_of_mul_lt_mul_right (show V*a p<U*a p by omega))
  apply bad_of_increment hq' hc hn
  by_contra! h
  have := Nat.le_of_dvd (by omega : 0<a q-a (q-1)-1) h₂
  have := greedy q (by omega)
  omega

theorem period_gap (hp : 3≤p) (hp' : p.Prime) (hq : 3≤q)
    (ha : U*a p=V*a q+1) (hd : H∣common p q U V)
    (hw : U*a (p-1)<V*a (q-1)) :
    V*(a q-a (q-1))+H+1≤U := by
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hw)
    (Nat.dvd_sub (hd.trans (Nat.gcd_dvd_right ..)) (hd.trans (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.mul_le_mul_left V (increasing (show q-1<q by omega)).le
  rw [OMA.A211384.prime_increment _ hp hp',mul_add,mul_one] at ha
  rw [Nat.mul_sub]
  omega

theorem stride_period (hu : Bad (k*p))
    (hp : 3≤p) (hp' : p.Prime) (hq : p<q) (hq' : 26≤q) (hc : ¬q.Prime)
    (hl : 2≤l) (hk : l+2≤k) (hkp : k≤p) (he : k*p-1=l*q)
    (hs : before (mult k p) (stride k (p-1)) ≤ mult (k-1) p)
    (ht : before (mult k p) (stride l (q-1)) ≤ mult l q)
    (hd : H∣common p q (mult k p) (mult l q))
    (hg : mult k p ≤ 2*mult l q + H) :
    Bad q ∧ Earlier (k*p) := by
  have h₀ := Nat.le_mul_of_pos_right k (show 0<p by omega)
  have h₁ := Nat.le_mul_of_pos_right l (show 0<q by omega)
  have h₂ := increasing (show k*(p-1)<l*(q-1) by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one];omega)
  rw [mult_eq k,mult_eq l] at h₂
  have h₃ := Nat.mul_le_mul_right (a (p-1)) (stride_left hp (by omega) hkp hs)
  have h₄ := Nat.mul_le_mul_right (a (q-1)) (stride_right hp hq hl (by omega) ht)
  have h₅ := hu.2.2.2.2
  rw [he,mult_eq k,mult_eq l] at h₅
  have h₆ := period_gap hp hp' (by omega : 3≤q) h₅ hd (h₃.trans_lt (h₂.trans_le h₄))
  have hqn := Nat.le_mul_of_pos_left q (show 0<l by omega)
  apply bad_of_increment hq' hc (by omega)
  by_contra! h
  have h₇ := Nat.mul_le_mul_left (mult l q) (show 2≤a q-a (q-1) by omega)
  rw [mul_comm _ 2] at h₇
  omega

end A211384Global
#print axioms A211384Global.period_descent
#print axioms A211384Global.stride_period
