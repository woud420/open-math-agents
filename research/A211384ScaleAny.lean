import A211384ScaleScan
import A211384GlobalCorners

/-!
# Prime powers at earlier indices bound arbitrary products

Let x,y divide n with xy≤n. If t<x and R is any prime power dividing
a(i) at some 1≤i≤y, then R a(x)≤(a(x)−a(t))a(n).
Indeed gcd(R,a(x)) and gcd(R,a(t)) are comparable by divisibility,
so the smaller divides the difference D=a(x)−a(t).
In the second case a(n)≥a(ty)+a(y) supplies the remaining difference.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t i q j H b z : ℕ}

private theorem auxiliary {s R : ℕ} (hs : 0<s) (hi : 0 < i) (hr : R∣a i) :
    R*a s ≤ (R.gcd (a s))*a (s*i) := by
  have h₀ := Nat.lcm_dvd (hr.trans (term_dvd (dvd_mul_left i s)))
    (term_dvd (dvd_mul_right s i))
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos _ (Nat.mul_pos hs hi)) h₀)

theorem preceding_product (ht : 0<t) (hl : t<x) (hxy : x*y≤n) (hy : y∣n)
    (hi : 0 < i) (hi' : i≤y) (hq : q.Prime) (hr : q^j∣a i) :
    q^j*a x ≤ (a x-a t)*a n := by
  let R := q^j
  let D := a x-a t
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left R (a x))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left R (a t))
  have h₀ := increasing hl
  have h₁ : 0<D := Nat.sub_pos_of_lt h₀
  rcases le_total u v with h|h
  · have h₂ : R.gcd (a x)∣R.gcd (a t) := by rw [hu,hv];exact pow_dvd_pow q h
    have h₃ := Nat.le_of_dvd h₁
      (Nat.dvd_sub (Nat.gcd_dvd_right ..) (h₂.trans (Nat.gcd_dvd_right ..)))
    exact (auxiliary (by omega : 0<x) hi hr).trans
      (Nat.mul_le_mul h₃ (increasing.monotone ((Nat.mul_le_mul_left x hi').trans hxy)))
  have h₂ : R.gcd (a t)∣R.gcd (a x) := by rw [hu,hv];exact pow_dvd_pow q h
  have h₃ := Nat.le_of_dvd h₁
    (Nat.dvd_sub (h₂.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..))
  have h₄ := increasing ((Nat.mul_lt_mul_of_pos_right hl (by omega : 0<y)).trans_le hxy)
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄)
    (Nat.dvd_sub (term_dvd hy) (term_dvd (dvd_mul_left y t)))
  have h₆ : R≤a y := (Nat.le_of_dvd (pos _ hi) hr).trans (increasing.monotone hi')
  have h₇ := (auxiliary ht hi hr).trans
    (Nat.mul_le_mul h₃ (increasing.monotone (Nat.mul_le_mul_left t hi')))
  have h₈ : a t+D=a x := Nat.add_sub_of_le h₀.le
  calc
    _ = R*a t + D*R := by rw [mul_comm D,←mul_add,h₈]
    _ ≤ D*a (t*y)+D*a y := Nat.add_le_add h₇ (Nat.mul_le_mul_left _ h₆)
    _ ≤ _ := by rw [←mul_add];exact Nat.mul_le_mul_left _ (by omega)

theorem preceding_strict (ht : 0<t) (hl : t<x) (hxy : x*y≤n) (hy : y∣n)
    (hi : 0 < i) (hi' : i≤y) (hq : q.Prime) (hr : q^j∣a i)
    (hg : a y < q^j*(a y-a z)) :
    a x*a y < (a x-a t)*(a y-a z)*a n := by
  have h₀ := Nat.mul_lt_mul_of_pos_right hg (pos _ (by omega : 0<x))
  rw [mul_comm (a y),mul_right_comm] at h₀
  rw [mul_right_comm]
  exact h₀.trans_le (Nat.mul_le_mul_right _ (preceding_product ht hl hxy hy hi hi' hq hr))

end A211384Global
#print axioms A211384Global.preceding_product
#print axioms A211384Global.preceding_strict
