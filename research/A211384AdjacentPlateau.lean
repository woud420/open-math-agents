import A211384AdjacentGap

/-!
# Consecutive quotients force exact multiplication on an interval

Write n=kp, n−1=lq. Suppose a(n)/a(p)=V+1 and a(n−1)/a(q)=V.
Then a(li)≤ V a(i) for all i in [p,q]. Once equality holds it
persists through q. Equality at p is automatic when V=a(l), by
coprimality of a(l) and a(p).
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem upper {n p q l V i : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hp : p≤ i) (hi : i≤ q) :
    mult l i≤ V := by
  have h₀ := increasing (show l * i<n by
    have := Nat.mul_le_mul_left l hi
    have := hu.1
    omega)
  have h₁ := Nat.mul_le_mul_right (V+1) (increasing.monotone hp)
  rw [mult_eq l i,ha] at h₀
  rw [mul_comm (a i)] at h₁
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    (show mult l i*a i<(V+1)*a i by omega))

theorem plateau {n p q l V i j : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hb : a (n-1)=a q*V)
    (hp : p≤ i) (hi : i≤ j) (hj : j≤ q)
    (he : a (l * i)=a i*V) : a (l * j)=a j*V := by
  have h₀ := upper hu hn ha (hp.trans hi) hj
  have h₁ := increasing.monotone (Nat.mul_le_mul_left l hi)
  rw [he,mult_eq l j] at h₁
  have h₂ := Nat.mul_le_mul_right V (increasing.monotone hp)
  have h₃ : a q*V+1=a p*V+a p := by
    have h := hu.2.2.2.2
    rw [ha,hb,mul_add,mul_one] at h
    exact h.symm
  have h₄ : V≤mult l j := by
    by_contra! h
    have h₅ := Nat.mul_le_mul (show mult l j+1≤ V by omega) (increasing.monotone hj)
    rw [add_mul,one_mul,mul_comm V] at h₅
    have := increasing.monotone (hp.trans hi)
    omega
  rw [mult_eq l j,le_antisymm h₀ h₄,mul_comm]

theorem saturated {n p q l V i : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hb : a (n-1)=a q*V)
    (hd : p∣n) (hp : 0<p) (hi : p≤ i) (hj : i≤ q)
    (he : V=a l) : a (l * i)=a i*V := by
  apply plateau hu hn ha hb le_rfl hi hj
  have h₀ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  have h₁ := (h₀.of_dvd_left (term_dvd hd)).of_dvd_right
    (term_dvd (show l∣n-1 by rw [hn];exact dvd_mul_right ..))
  have h₂ := h₁.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left p l))
    (term_dvd (dvd_mul_right l p))
  have hl : 0<l := Nat.pos_of_mul_pos_right (by rw [←hn];have := hu.1;omega)
  have h₃ := Nat.le_of_dvd (pos _ (Nat.mul_pos hl hp)) h₂
  have h₄ := upper hu hn ha le_rfl (hi.trans hj)
  have h₅ := Nat.mul_le_mul_right (a p) h₄
  rw [←mult_eq,mul_comm V,he] at h₅
  rw [he]
  exact le_antisymm h₅ h₃

theorem prime_width {n p q l V j : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hb : a (n-1)=a q*V)
    (h : a (l*p)=a p*V) (hj : j.Prime) (hj₀ : 3≤ j) (hi : p<j) (hj' : j≤ q) :
    a (l * j)=a (l*(j-1))+V := by
  rw [plateau hu hn ha hb le_rfl hi.le hj' h,
      plateau hu hn ha hb le_rfl (show p≤ j-1 by omega) (by omega) h,
      OMA.A211384.prime_increment _ hj₀ hj,add_mul,one_mul]

#print axioms plateau
#print axioms saturated
#print axioms prime_width
end A211384Adjacent
