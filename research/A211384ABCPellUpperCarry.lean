import Mathlib.Tactic

/-!
# The first two coefficients of an almost exact cube

Let x be large with d(Z³−(xP)³) bounded by a small multiple of x⁴
and P comparable to x. Then y = Z−xP is small and the constant
coefficient of the difference must equal d y³. The remaining quotient
by x is 3d y P Z. Cubing this and reducing modulo x forces an exact
identity on the linear coefficient.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2000000

private theorem cancel_large {x n : ℤ} (hn : x∣n) (hb : |n|<x) : n=0 := by
  by_contra! h
  have := Int.le_of_dvd (abs_pos.mpr h) (show x ∣ |n| by
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h]
      exact hn
    rw [abs_of_nonpos h]
    exact dvd_neg.mpr hn)
  omega

theorem gap {z t : ℤ} (hz : 0≤z) (ht : 0≤t) :
    |z-t| *t^2 ≤ |z^3-t^3| := by
  rw [show z^3-t^3=(z-t)*(t^2+z*t+z^2) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤t^2+z*t+z^2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

theorem terms {M x : ℤ} (hm : 100≤M) (hx : M^100≤x) :
    100*M^10 < x := by
  have h₁ : 100*M^10 ≤ M^11 := by rw [pow_succ' M 10];gcongr
  exact h₁.trans_lt ((pow_lt_pow_right₀ (by omega : 1<M) (by decide : 11<100)).trans_le hx)

theorem minor {M x Z t u v : ℤ} (hm : 100≤M) (hx : M^100≤x)
    (hz : 0≤Z) (ht : 0<t) (hu : |u|≤M) (hv : |v|≤M)
    (he : Z^3=(t*x)^3+u*x+v) : v=0 := by
  have hm₀ : 0<M := by omega
  have h₁ := terms hm hx
  have h₂ : M≤M^10 := le_self_pow₀ (by omega) (by decide)
  have hx₀ : 0<x := by omega
  have h₃ : |Z^3-(t*x)^3|<x^2 := by
    rw [he,add_assoc,add_sub_cancel_left]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_of_pos hx₀]
    have h₄ : M≤M*x := le_mul_of_one_le_right hm₀.le (by omega)
    nlinarith only [mul_lt_mul_of_pos_right (by omega : 2*M<x) hx₀,
      mul_le_mul_of_nonneg_right hu hx₀.le,hv,h₄]
  have h₅ := (gap hz (mul_pos ht hx₀).le).trans_lt h₃
  have h₆ : Z=t*x := by
    by_contra hn
    have h₇ : 1≤|Z-t*x| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    have h₈ : x≤t*x := le_mul_of_one_le_left hx₀.le (by omega)
    exact h₅.not_ge ((pow_le_pow_left₀ hx₀.le h₈ _).trans
      (le_mul_of_one_le_left (sq_nonneg _) h₇))
  apply cancel_large (x:=x) _ (by omega)
  exact ⟨-u,by rw [h₆] at he;linarith only [he]⟩

theorem carry {M x d Z P L J F U S B : ℤ} (hm : 100≤M) (hx : M^100≤x)
    (hd : 0<d) (hd' : d≤M) (hz : 0≤Z) (hp : 0≤P) (hp' : x^3≤2*P^3)
    (hl : |L|≤M) (hj : |J|≤M) (hf : |F|≤M) (hu : |U|≤M) (hs : |S|≤M) (hb : |B|≤M)
    (he : d*(Z^3-(x*P)^3)=x*(x*(x*(x*L+J)+F)+U)+S)
    (hB : x∣d*P^3-B) : U^3=27*B*S^2 := by
  have hm₀ : 0<M := by omega
  have h₁ := terms hm hx
  have h₂ : M≤M^10 := le_self_pow₀ (by omega) (by decide)
  have hx₀ : 0<x := by omega
  have hx₁ : 1≤x := by omega
  have hP : x≤2*P := by
    by_contra! hn
    have ht := pow_lt_pow_left₀ hn (by positivity) (by decide : 3≠0)
    nlinarith only [hp',ht,show 0≤P^3 by positivity]
  let y := Z-x*P
  have h₃ : |x*(x*(x*(x*L+J)+F)+U)+S|≤5*M*x^4 := by
    rw [show x*(x*(x*(x*L+J)+F)+U)+S=L*x^4+J*x^3+F*x^2+U*x+S by ring]
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (add_le_add_left
      (abs_add_le _ _) _) _) _) ?_
    simp only [abs_mul,abs_pow,abs_of_pos hx₀]
    have hx₂ : x≤x^4 := le_self_pow₀ hx₁ (by decide)
    have hx₃ : 1≤x^4 := one_le_pow₀ hx₁
    calc
      _ ≤ M*x^4+M*x^4+M*x^4+M*x^4+M*x^4 := by
        gcongr <;> first | omega | exact hs.trans (le_mul_of_one_le_right hm₀.le hx₃)
      _ = _ := by ring
  have hy : |y|≤20*M := by
    have h₄ : |y| *(x*P)^2≤5*M*x^4 := by
      apply (gap hz (mul_nonneg hx₀.le hp)).trans
      rw [←he,abs_mul,abs_of_pos hd] at h₃
      exact (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1≤d)).trans h₃
    have h₅ := pow_le_pow_left₀ hx₀.le hP 2
    apply le_of_mul_le_mul_right _ (show 0<x^4 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h₅ (show 0≤|y| *x^2 by positivity),h₄]
  have hS : d*y^3=S := by
    apply sub_eq_zero.mp
    apply cancel_large (x:=x)
    · refine ⟨(x*(x*(x*L+J)+F)+U)-3*d*y*P*Z,?_⟩
      unfold y
      linear_combination he
    apply lt_of_le_of_lt (abs_sub ..)
    rw [abs_mul,abs_of_pos hd,abs_pow]
    calc
      _ ≤ M*(20*M)^3+M := by gcongr
      _ = 8000*M^4+M := by ring
      _ ≤ 8001*M^4 := by linarith only [le_self_pow₀ (by omega : 1≤M) (by decide : 4≠0)]
      _ < M^2*M^4 := by gcongr;nlinarith
      _ = M^6 := by ring
      _ < x := (pow_lt_pow_right₀ (by omega : 1<M) (by decide : 6<100)).trans_le hx
  have hU : U ≡ 3*d*y*P*Z [ZMOD x] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨x*(x*L+J)+F,?_⟩
    apply mul_left_cancel₀ hx₀.ne'
    unfold y at *
    linear_combination he - hS
  have hZ : d*Z^3 ≡ S [ZMOD x] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(x*(x*(x*L+J)+F)+U)-d*x^2*P^3,?_⟩
    linear_combination -he
  have h₄ : U^3 ≡ 27*B*S^2 [ZMOD x] := by
    apply (hU.pow 3).trans
    rw [show (3*d*y*P*Z)^3=27*(d*P^3)*(d*y^3)*(d*Z^3) by ring,hS,pow_two,←mul_assoc (27*B) S]
    exact ((((Int.modEq_iff_dvd.mpr hB).symm.mul_left 27).mul_right S).mul hZ)
  apply sub_eq_zero.mp
  apply cancel_large (x:=x) (Int.modEq_iff_dvd.mp h₄.symm)
  apply lt_of_le_of_lt (abs_sub ..)
  rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_of_pos (by decide : 0<(27:ℤ))]
  calc
    _ ≤ M^3+27*M*M^2 := by gcongr
    _ = 28*M^3 := by ring
    _ ≤ 100*M^10 := by gcongr <;> omega
    _ < x := h₁

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.carry
