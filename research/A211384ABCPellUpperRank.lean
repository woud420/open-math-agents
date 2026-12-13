import A211384ABCPellUpperApprox

/-!
# Determinants from a common pair of abscissas

Apply the sixth-root estimate twice. The leading terms are proportional.
After cancellation the error has absolute value below one, while
the main term is an integer. A nonzero first determinant therefore
forces a square twist.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2200000

private theorem bound {M x y : ℝ}
    (hm : 100≤M) (hx : M^100≤x) (hy : x≤y) (h : y^10≤x^11) :
    2*M^36*(y/x)^6 < x := by
  have hm₀ : 1≤M := by linarith
  have hx₀ : 0<x := lt_of_lt_of_le (by positivity) hx
  have hy₀ := hx₀.trans_le hy
  have h₁ : (y/x)^10 ≤ x := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have h₂ : (2*M^36)^10 < x^4 := calc
    _ = 2^10*M^360 := by ring
    _ < M^40*M^360 := by
      gcongr
      nlinarith only [hm,pow_le_pow_right₀ hm₀ (by decide : 2≤40)]
    _ = (M^100)^4 := by ring
    _ ≤ _ := by gcongr
  apply lt_of_pow_lt_pow_left₀ 10 hx₀.le
  rw [mul_pow,←pow_mul,mul_comm 6 10,pow_mul]
  apply lt_of_lt_of_eq _ (show x^4*x^6=x^10 by ring)
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₂
    (pow_le_pow_left₀ (by positivity) h₁ 6) (by positivity) (by positivity)

private theorem joint {M x y B C R P : ℝ}
    (hm : 100≤M) (hx : M^100≤x) (hy : x≤y) (h : y^10≤x^11)
    (hb : |B|≤M) (hc : |C|≤M)
    (hr : |R-B^6*(y/x-x/y)^6| * x ≤ M^30*(y/x)^6)
    (hp : |P-C^6*(y/x-x/y)^6| * x ≤ M^30*(y/x)^6) :
    |C^6*R-B^6*P| < 1 := by
  have hx₀ : 0<x := lt_of_lt_of_le (by positivity) hx
  have hy₀ := hx₀.trans_le hy
  apply lt_of_mul_lt_mul_right _ hx₀.le
  rw [one_mul,show C^6*R-B^6*P=C^6*(R-B^6*(y/x-x/y)^6)-B^6*(P-C^6*(y/x-x/y)^6) by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub ..) hx₀.le)
  rw [add_mul,abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc (|C|^6),mul_assoc (|B|^6)]
  apply lt_of_le_of_lt _ (bound hm hx hy h)
  calc
    _ ≤ M^6*(M^30*(y/x)^6)+M^6*(M^30*(y/x)^6) := by gcongr
    _ = _ := by ring

theorem rank {M x y d A B k C r s v w : ℤ}
    (hm : 100≤M) (hx : M^100≤x) (hy : x≤y) (h : y^10≤x^11)
    (hd : 1≤d) (hd' : d≤M) (ha : 1≤A) (ha' : A≤M) (hb : |B|≤M)
    (hk : 1≤k) (hk' : k*A≤M) (hc : |C|≤M)
    (hr : 0≤r) (hs : 0≤s) (hv : 0≤v) (hw : 0≤w)
    (h₁ : |d*r^6-d*A*x^6-B*x^4|≤M*x^3) (h₂ : |d*s^6-d*A*y^6-B*y^4|≤M*y^3)
    (h₃ : |d*v^6-d*(k*A)*x^6-C*x^4|≤M*x^3) (h₄ : |d*w^6-d*(k*A)*y^6-C*y^4|≤M*y^3)
    (hne : C≠0) (hdet : y*r ≠ x*s) :
    IsSquare (k:ℚ) := by
  let R := (6*d)^6*A^5*(y*r-x*s)^6
  let P := (6*d)^6*(k*A)^5*(y*v-x*w)^6
  have h₅ : |C^6*R-B^6*P|<1 := by
    unfold R P
    replace h₁ : Approx M d A B x r := by unfold Approx;exact_mod_cast h₁
    replace h₂ : Approx M d A B y s := by unfold Approx;exact_mod_cast h₂
    replace h₃ : Approx M d (↑k*↑A) C x v := by unfold Approx;exact_mod_cast h₃
    replace h₄ : Approx M d (↑k*↑A) C y w := by unfold Approx;exact_mod_cast h₄
    have hm' : (100:ℝ)≤M := by exact_mod_cast hm
    have hx' : (M:ℝ)^100≤x := by exact_mod_cast hx
    have hy' : (x:ℝ)≤y := by exact_mod_cast hy
    have hx₀ := (pow_le_pow_right₀ (by linarith : (1:ℝ)≤M) (by decide : 20≤100)).trans hx'
    have h₆ := estimate hm' hx₀ hy' (by exact_mod_cast hd) (by exact_mod_cast hd')
      (by exact_mod_cast ha) (by exact_mod_cast ha') (by exact_mod_cast hb)
      (by exact_mod_cast hr) (by exact_mod_cast hs) h₁ h₂
    have h₇ := estimate hm' hx₀ hy' (by exact_mod_cast hd) (by exact_mod_cast hd')
      (by exact_mod_cast one_le_mul_of_one_le_of_one_le hk ha) (by exact_mod_cast hk')
      (by exact_mod_cast hc) (by exact_mod_cast hv) (by exact_mod_cast hw) h₃ h₄
    exact_mod_cast joint hm' hx' hy' (by exact_mod_cast h) (by exact_mod_cast hb)
      (by exact_mod_cast hc) h₆ h₇
  rw [abs_lt] at h₅
  have h₆ : C^6*R=B^6*P := by omega
  have h₇ : (C^3*(y*r-x*s)^3)^2 = k*(B^3*k^2*(y*v-x*w)^3)^2 := by
    apply mul_left_cancel₀ (by positivity : (6*d)^6*A^5≠0)
    unfold R P at h₆
    linear_combination h₆
  let p := C^3*(y*r-x*s)^3
  let q := B^3*k^2*(y*v-x*w)^3
  have hp₀ : p≠0 := mul_ne_zero (pow_ne_zero _ hne)
    (pow_ne_zero _ (sub_ne_zero.mpr hdet))
  have hq₀ : q≠0 := by
    change p^2=k*q^2 at h₇
    intro hq
    exact (pow_ne_zero 2 hp₀) (by rw [h₇,hq];ring)
  have hq₁ : (q:ℚ)≠0 := by exact_mod_cast hq₀
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(p:ℚ)/q,?_⟩
  rw [div_pow,eq_div_iff (by positivity)]
  exact_mod_cast h₇.symm

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.rank
