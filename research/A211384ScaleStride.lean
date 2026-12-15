import A211384GlobalTransfer

/-!
# Descent through the two preceding strides

Given products kp and lq with k>l and p<q on either side of a unit step,
write U=a(kp)/a(p), V=a(lq)/a(q). For k≤p the previous quotient at k
strictly exceeds a((k−1)p)/a(p). The previous quotient at l is strictly
less than U. These two tests use just the residue classes of U−1 with
respect to the strides at k(p−1) and l(q−1).
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {p q k l n : ℕ}

def before (U R : ℕ) := (U-1)/R*R

private theorem before_ge {x U R : ℕ} (h : x<U) (hd : R∣x) :
    x≤before U R := by
  unfold before
  exact (Nat.div_mul_cancel hd).symm.le.trans
    (Nat.mul_le_mul_right R (Nat.div_le_div_right (by omega)))

theorem stride_left (hp : 3≤p) (hk : 2≤k) (hkp : k≤p)
    (hs : before (mult k p) (stride k (p-1)) ≤ mult (k-1) p) :
    mult k p ≤ mult k (p-1) := by
  have h₀ := increasing.monotone (show (k-1)*p≤k*(p-1) by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one];omega)
  rw [mult_eq (k-1) p, mult_eq k (p-1)] at h₀
  by_contra! h
  have h₁ := (before_ge h (stride_dvd hk (by omega))).trans hs
  have h₂ := Nat.mul_le_mul_right (a (p-1)) h₁
  have h₃ := Nat.mul_lt_mul_of_pos_left (increasing (show p-1<p by omega))
    ((show 0<k-1 by omega).trans_le (mult_lower (by omega : 0<p) _))
  omega

theorem stride_right (hp : 3≤p) (hq : p<q) (hl : 2≤l)
    (hw : l*q ≤ k*p+1) (hs : before (mult k p) (stride l (q-1)) ≤ mult l q) :
    mult l (q-1) ≤ mult l q := by
  have h₀ := increasing (show l*(q-1)<k*p by
    rw [Nat.mul_sub,mul_one];have := Nat.le_mul_of_pos_left q (show 0<l by omega);omega)
  rw [mult_eq l (q-1),mult_eq k p] at h₀
  have h₁ := Nat.mul_le_mul_left (mult l (q-1))
    (increasing.monotone (show p≤q-1 by omega))
  exact (before_ge (Nat.lt_of_mul_lt_mul_right (h₁.trans_lt h₀))
    (stride_dvd hl (by omega))).trans hs

theorem half_span (x y : ℕ) (h : x≤y) : a x + a ((y-x)/2) ≤ a y := by
  let b := (y-x)/2
  by_cases hb : b=0
  · change a x+a b≤a y
    rw [hb,show a 0=0 by decide,add_zero]
    exact increasing.monotone h
  have hb' : 0<b := by omega
  let t := x/b+1
  have h₀ : x<t*b := by simpa only [t,add_mul,one_mul] using Nat.lt_div_mul_add (a:=x) hb'
  have h₁ : (t+1)*b≤y := by
    have := Nat.div_mul_le_self x b
    unfold t
    rw [add_mul,add_mul,one_mul]
    unfold b at *
    omega
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right (show t<t+1 by omega) hb')
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂)
    (Nat.dvd_sub (term_dvd (dvd_mul_left b (t+1))) (term_dvd (dvd_mul_left b t)))
  have h₄ := increasing h₀
  have h₅ := increasing.monotone h₁
  change a x+a b≤a y
  omega

theorem prior_gap (hp : 3≤p) (hp' : p.Prime) (hq : p<q) (hk : l<k)
    (he' : k*p≤l*q+1)
    (ha : a (l*q) ≤ a (k*p)+1)
    (hs : mult k p≤mult k (p-1)) (ht : mult l (q-1)≤mult l q) :
    mult l q*(a q-a (q-1)) + a ((k-l-1)/2) ≤ mult k p+1 := by
  have h₀ := Nat.le_mul_of_pos_right l (show 0<q by omega)
  have h₁ := Nat.le_mul_of_pos_right k (show 0<p by omega)
  have h₂ : k*(p-1)≤l*(q-1) := by rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one];omega
  have h₃ : (k-l-1)/2 ≤ (l*(q-1)-k*(p-1))/2 := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
    omega
  have h₄ := half_span _ _ h₂
  have h₅ := increasing.monotone h₃
  have h₆ := Nat.mul_le_mul_right (a (p-1)) hs
  have h₇ := Nat.mul_le_mul_right (a (q-1)) ht
  have h₈ := Nat.mul_le_mul_left (mult l q) (increasing (show q-1<q by omega)).le
  rw [mult_eq k,mult_eq l] at h₄
  rw [mult_eq k,mult_eq l,OMA.A211384.prime_increment p hp hp',mul_add,mul_one] at ha
  rw [Nat.mul_sub]
  omega

theorem stride_descent (hu : Bad n)
    (hp : 3≤p) (hp' : p.Prime) (hq : p<q) (hq' : 26≤q) (hc : ¬q.Prime)
    (hl : 2≤l) (hk : l<k) (hkp : k≤p)
    (he : (n=k*p ∧ n-1=l*q) ∨ (n=l*q ∧ n-1=k*p))
    (hs : before (mult k p) (stride k (p-1)) ≤ mult (k-1) p)
    (ht : before (mult k p) (stride l (q-1)) ≤ mult l q)
    (hg : mult k p+1 < 2*mult l q + a ((k-l-1)/2)) :
    Bad q ∧ Earlier n := by
  have h₀ : l*q≤k*p+1 ∧ k*p≤l*q+1 ∧ a (l*q)≤a (k*p)+1 := by
    have := hu.2.2.2.2
    rcases he with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [←h,←h'] <;> omega
  have h₁ := prior_gap hp hp' hq hk h₀.2.1 h₀.2.2
    (stride_left hp (by omega) hkp hs) (stride_right hp hq hl h₀.1 ht)
  have h₂ : a q=a (q-1)+1 := by
    have := increasing (show q-1<q by omega)
    by_contra! h
    have h₃ := Nat.mul_le_mul_left (mult l q) (show 2≤a q-a (q-1) by omega)
    rw [mul_comm _ 2] at h₃
    omega
  have h₃ : Bad q := ⟨by omega,hc,by omega,by omega,h₂⟩
  have h₄ : q<l*q := by simpa using Nat.mul_lt_mul_of_pos_right hl (by omega : 0<q)
  exact ⟨h₃,q,by rcases he with ⟨h,h'⟩|⟨h,h'⟩ <;> omega,h₃⟩

end A211384Global
#print axioms A211384Global.stride_descent
