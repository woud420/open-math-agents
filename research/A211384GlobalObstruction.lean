import A211384GlobalCorners

/-!
# Consequences of the exceptional product inequality

Write A=a(n), X=a(x), Y=a(y), D=X−a(t) and E=Y−a(z)
where x,y divide n, xy≤n, t<x and z<y. If ADE≤XY, then
a strict increase E>1 forces DE<gcd(a(t),Y). This and
gcd(X,Y)≥DE imply DE²<Y, so a jump E≥√Y never causes the exception.
The earlier multiple tx also shows DE A>XY whenever t<x≤y and Y<EX.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3500000

variable {n x y t z b H : ℕ}

theorem prior_square_floor (ht₀ : 0<t) (ht : t<x) (hx : x∣n) (hs : x*x≤n) :
    a x*a x ≤ (a x-a t)*a n := by
  let g := (a t).gcd (a x)
  have h₀ := corner_floor ht₀ ht (show 0<x by omega) hs hx
  have h₁ : g∣a x-a t := Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have h₂ := increasing ht
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) h₁
  have h₄ := Nat.mul_le_mul_right (a n-a x) h₃
  rw [Nat.mul_sub,Nat.mul_sub,Nat.sub_mul (a x) (a t) (a x)] at h₄
  have h₅ := increasing.monotone (Nat.le_of_dvd (by nlinarith : 0<n) hx)
  have h₆ := Nat.mul_le_mul_left (a x-a t) h₅
  rw [Nat.sub_mul (a x) (a t) (a x)] at h₆
  have h₇ := Nat.mul_le_mul_right (a x) h₂.le
  unfold g at *
  omega

theorem strict_of_near (ht₀ : 0<t) (ht : t<x) (hx : x∣n) (hs : x*x≤n)
    (h : a y<(a y-a z)*a x) : a x*a y<(a x-a t)*(a y-a z)*a n := by
  have h₀ := Nat.mul_lt_mul_of_pos_left h (pos x (by omega))
  have h₁ := Nat.mul_le_mul_left (a y-a z) (prior_square_floor ht₀ ht hx hs)
  rw [mul_left_comm (a x)] at h₀
  rw [←mul_assoc _ _ (a n),mul_comm (a y-a z) (a x-a t)] at h₁
  exact h₀.trans_le h₁

theorem small_product_gcd (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hd : y∣n) (hE : 2≤a y-a z)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    (a x-a t)*(a y-a z) < (a t).gcd (a y) := by
  have h₀ := corner_floor ht₀ ht (show 0<y by omega) hxy hd
  have h₁ := increasing ht
  have h₂ := increasing.monotone
    (Nat.le_of_dvd (by nlinarith : 0<n) hd)
  by_contra! h
  have h₃ := Nat.mul_le_mul_right (a n-a y) h
  rw [Nat.mul_sub,Nat.mul_sub] at h₃
  have h₄ := Nat.mul_le_mul_left (a x-a t) hE
  have h₅ := Nat.mul_lt_mul_of_pos_right
    (show a x-a t<(a x-a t)*(a y-a z) by omega) (pos y (by omega))
  have h₆ := Nat.mul_le_mul_left ((a x-a t)*(a y-a z)) h₂
  rw [Nat.sub_mul] at h₅
  omega

private theorem overlap {X Y T : ℕ} (h : T<X) (hy : 0<Y) :
    X.gcd Y*T.gcd Y ≤ (X-T)*Y := by
  have h₀ : (X.gcd Y).gcd (T.gcd Y) ∣ X-T :=
    Nat.dvd_sub ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
  have h₁ : (X.gcd Y).lcm (T.gcd Y) ∣ Y :=
    Nat.lcm_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) h₀) (Nat.le_of_dvd (by omega) h₁)

theorem small_product_square (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hx : x∣n) (hd : y∣n) (hE : 2≤a y-a z)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    (a x).gcd (a y)*(a y-a z)<a y ∧ (a x-a t)*(a y-a z)^2<a y := by
  have hn : 0<n := by nlinarith
  have h₀ := small_product_gcd ht₀ ht hz hxy hd hE hs
  have h₁ := overlap (increasing ht) (pos y (by omega))
  have h₂ := Nat.mul_lt_mul_of_pos_left h₀
    (Nat.gcd_pos_of_pos_right (a x) (pos y (by omega)))
  rw [mul_left_comm] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left (h₂.trans_le h₁)
  refine ⟨h₃,?_⟩
  have h₄ := Nat.le_of_dvd (pos n hn) (Nat.lcm_dvd (term_dvd hx) (term_dvd hd))
  have h₅ := (Nat.mul_le_mul_left _ h₄).trans hs
  rw [←Nat.gcd_mul_lcm (a x) (a y)] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (Nat.lcm_pos (pos _ (by omega)) (pos _ (by omega)))
  rw [sq,←mul_assoc]
  exact (Nat.mul_le_mul_right _ h₆).trans_lt h₃

theorem strict_of_large (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hx : x∣n) (hd : y∣n) (hE : 2≤a y-a z)
    (h : a y≤(a x-a t)*(a y-a z)^2) :
    a x*a y<(a x-a t)*(a y-a z)*a n := by
  by_contra! hs
  exact h.not_gt (small_product_square ht₀ ht hz hxy hx hd hE hs).2

#print axioms prior_square_floor
#print axioms strict_of_near
#print axioms small_product_square
#print axioms strict_of_large
end A211384Global
