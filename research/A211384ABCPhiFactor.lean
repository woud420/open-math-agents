import A211384ABCPhiSize

/-!
# The leading linear factor must be Y

If t>1 in B=(XZ+1)(tX−1), the determinant estimate gives
Z+1=tY. This is impossible when 3 divides both Y and XZ.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8000

variable {A B X Y U V Z t b : ℕ}

theorem cofactor (hx : X=Y+1) (hy : 0<Y) (hl : 300*L 2≤L X)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (hA : Fourth A B X Y) (hu : A=X*U) (hv : B=Y*V) (he : A=B+1)
    (hB : B=(X*Z+1)*b) (hz : X≤Z) (h₁ : 3∣Y) (h₂ : 3∣X*Z) : b=Y := by
  have hx₀ : 0<X := by omega
  have hf : X∣b+1 := by
    have h₃ : X∣(X*Z+1)*b+1 := by rw [←hB,←he,hu]; exact dvd_mul_right ..
    rw [add_mul,one_mul,add_assoc] at h₃
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp h₃
  obtain ⟨t,ht⟩ := hf
  rw [mul_comm] at ht
  have ht₀ := Nat.pos_of_mul_pos_right (show 0<t*X by omega)
  by_cases ht₁ : t=1
  · rw [ht₁,one_mul] at ht;omega
  have ht₂ : 1<t := by omega
  obtain ⟨j,w,hj,hw,hj',hw',hvw⟩ := split hx hy ht₂ ht (hv.symm.trans hB)
  obtain ⟨_,hr,hs,_⟩ := size_rad hx hy hl hA hu hv he
  obtain ⟨hj₀,ht₃⟩ := size_coeff hx hy hl hu (by rw [he,hB]) hz ht ht₂ hj hj' hs
  have hj₁ := determinant (by omega) ht₂ hj hw ht hw' hvw h₀ hr hj₀ ht₃
  have h₃ : Z+1=Y*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<t-1 by omega)
    rw [←hj',hj₁];ring
  have h₄ := dvd_mul_of_dvd_left h₁ t
  rw [←h₃] at h₄
  rcases Nat.prime_three.dvd_mul.mp h₂ with h|h <;> omega

theorem prime_phi :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2+p+1)=a (p^2+p)+1 →
      a (p^3-1)=a (p-1)*a (p^2+p+1) ∧
      a (p^3)=a (p-1)*a (p^2+p)+a p := by
  filter_upwards [cubes_only,eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (300*L 2)),
    A211384Wide.L_atTop.eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p hc hp₅ hl ht hp hs hm hΦ
  have hA := (hc hp 3 (by decide) hs hm).2.1
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have hy := pos (p-1) (by omega)
  have hX := pos _ hp.pos
  have h₁ : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega);omega))
  have h₂ : 3∣a (p^2+p) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p^2+p by rw [sq,←Nat.mul_succ];exact Nat.even_mul_succ_self p |>.two_dvd))
  obtain ⟨U,hU⟩ := term_dvd (dvd_pow_self p (by decide : 3≠0))
  obtain ⟨V,hV⟩ := term_dvd (show p-1∣p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3))
  obtain ⟨Z,hZ⟩ := term_dvd (show p∣p^2+p by rw [sq];exact dvd_add (dvd_mul_right ..) dvd_rfl)
  obtain ⟨b,hb⟩ := term_dvd (show p^2+p+1∣p^3-1 by
    refine ⟨p-1,?_⟩
    rw [Nat.mul_sub,mul_one,show (p^2+p+1)*p=p^3+p^2+p by ring]
    omega)
  have hz : a p≤Z := by
    apply Nat.le_of_mul_le_mul_left _ hX
    rw [←sq,←hZ]
    exact (square_floor hp (by omega)).trans (increasing.monotone (by omega))
  change 2*(heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₃ := cofactor hx hy hl (by linarith only [ht]) hA hU hV hs
    (by rw [hb,hΦ,hZ]) hz h₁ (by rwa [←hZ])
  rw [h₃,mul_comm] at hb
  refine ⟨hb,?_⟩
  rw [hs,hb,hΦ,mul_add,mul_one]
  omega

#print axioms prime_phi
end A211384Bridge.Phi
