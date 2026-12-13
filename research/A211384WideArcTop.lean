import A211384WideArc

/-!
# The endpoint multiplier divides twice the exponent

For T=X^e we have T=1+Y(e+Yk). The exact tangent gives
d(v−k₀(u−v))=2Y with d=y−x and k₀=(T−1)/Y.
The multiplier Q=2Y/d therefore lies in ℕ. Since y is a multiple
of Y, the identity Qy=2(T−1) yields Q∣2e.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 2200000

private theorem scaled_binomial (Y e : ℕ) :
    ∃ k : ℕ, (Y+1)^e=Y*(Y*k+e)+1 := by
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨(Y+1)*k+e,by rw [pow_succ,hk];ring⟩

theorem multiplier {X Y x y u v e : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hxy : x<y) (h₀ : y*v+1=(X^e)^2)
    (h₁ : (y-x)*(u-v)=Y^2) (h₂ : (y-x)*v=Y*(X^e+1)) (h₃ : Y∣y) :
    ∃ Q : ℕ, 0<Q ∧ Q∣2*e ∧ Q*x+2*X=2*X^e ∧ Q*y+2=2*X^e := by
  obtain ⟨k,hk⟩ := scaled_binomial Y e
  rw [←hx] at hk
  have hd : 0<y-x := Nat.sub_pos_of_lt hxy
  have hd₁ : y-x∣2*Y := by
    have h : (y-x)*v=Y^2*(Y*k+e)+2*Y := by rw [h₂,hk];ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left
      (show y-x∣Y^2 from ⟨_,h₁.symm⟩) _)).mp (h ▸ dvd_mul_right ..)
  obtain ⟨Q,hQ⟩ := hd₁
  have hQ₀ : 0<Q := Nat.pos_of_mul_pos_left (show 0<(y-x)*Q by rw [←hQ];omega)
  have h₄ : Q*y+2=2*X^e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<Y*(X^e+1) by positivity)
    have h₅ : Y*(X^e+1)*(Q*y)=2*Y*(y*v) := by
      rw [←h₂,hQ];ring
    rw [mul_add,h₅]
    nlinarith only [congrArg (fun z => 2*Y*z) h₀]
  have h₅ : Q*x+2*X=2*X^e := by
    rw [Nat.sub_mul] at hQ
    have h₅ := Nat.mul_le_mul_right Q hxy.le
    rw [mul_comm y,mul_comm x] at hQ h₅
    omega
  have h₆ : Q∣2*Y := ⟨y-x,by rw [mul_comm Q];exact hQ⟩
  refine ⟨Q,hQ₀,?_,h₅,h₄⟩
  have h₇ : Y*Q∣Y*(2*Y*k+2*e) := by
    rw [show Y*(2*Y*k+2*e)=Q*y by nlinarith only [hk,h₄], mul_comm Q]
    exact mul_dvd_mul h₃ dvd_rfl
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₆ k)).mp
    (Nat.dvd_of_mul_dvd_mul_left hy h₇)


theorem arc_top {p j e : ℕ}
    (hp : p.Prime) (hp' : 15≤p) (hj : p-1=2*j) (_he : 11≤e)
    (hs : a (p^2)=a (p^2-1)+1) (hw : window p=(a p)^2)
    (ha : a (p^2)=(a p)^(2*e))
    (hex : ¬ NearSquare (a (p^2)) (max (window p)
      ((a (p*j+j)-a (p*j))*(a (p*(p-1))/a (p*j)-a (p^2-1)/a (p*j+j)))))
    (hv : a (p^2-1)/a (p*j+j)<a (p*(p-1))/a (p*j)) :
    ∃ Q : ℕ, 0<Q ∧ Q∣2*e ∧ Q*a (p*j)+2*a p=2*(a p)^e ∧
      Q*a (p*j+j)+2=2*(a p)^e := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have hx : a (p*j)∣a (p*(p-1)) := by rw [hj];exact term_dvd ⟨2,by ring⟩
  have h₁ : p^2-1=2*(p*j+j) := by rw [show p=2*j+1 by omega,add_sq,one_pow,Nat.add_sub_cancel];ring
  have hy : a (p*j+j)∣a (p^2-1) := term_dvd (h₁ ▸ dvd_mul_left ..)
  have hxy := SuperGrowth.increasing (show p*j<p*j+j by omega)
  have h₂ : a (p^2)=(a p^e)^2 := by rw [ha,←pow_mul,mul_comm e]
  have h₃ : a (p*j)*(a (p*(p-1))/a (p*j))+a p^2=(a p^e)^2 := by
    rw [Nat.mul_div_cancel' hx,←h₂]
    unfold window at hw
    have := SuperGrowth.increasing (show p*(p-1)<p^2 by
      rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
    omega
  have h₄ : a (p*j+j)*(a (p^2-1)/a (p*j+j))+1=(a p^e)^2 := by
    rw [Nat.mul_div_cancel' hy,←h₂,hs]
  have hf : 4<a j := lt_of_lt_of_le (by omega : 4<j) (SuperGrowth.increasing.id_le j)
  have hf' : a j∣a (p-1) := term_dvd (hj ▸ dvd_mul_left ..)
  have hd : a j∣a (p*j+j)-a (p*j) := Nat.dvd_sub (term_dvd (dvd_add (dvd_mul_left ..) dvd_rfl))
    (term_dvd (dvd_mul_left ..))
  rw [hw,h₂] at hex
  have h₅ := (perfect_twist h₀ hxy hv h₃ h₄ hf hf' hd).resolve_left hex
  apply multiplier h₀ (pos _ (by omega)) hxy h₄ h₅.1 h₅.2
  apply term_dvd
  refine ⟨j+1,?_⟩
  rw [show p=2*j+1 by omega,Nat.add_sub_cancel];ring

#print axioms arc_top
end A211384Wide
