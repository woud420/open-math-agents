import A211384ABCPhiQuad

/-!
# Two possible cofactors for every small earlier increment

If D is the increment at Φ=p²+p+1, and b=a(p³−1)/a(Φ),
then Db+1 is a multiple of X. For D^1000≤X the multiple is
either 1 or 4. In the second case both quotients are squares.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {A B X Y U V Z D b : ℕ}

theorem classify (hx : X=Y+1) (hx₀ : 5≤X) (hl : 1000*L 2≤L X)
    (h₀ : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (hA : Fourth A B X Y) (hu : A=X*U) (hv : B=Y*V) (he : A=B+1)
    (hB : B=(X*Z+D)*b) (hz : X≤Z) (hD : 0<D) (hd : D^1000≤X) :
    D*b=Y ∨ (D*b=4*Y+3 ∧ Z+D=4*Y*D ∧ U=(4*Y+1)^2 ∧ V=(4*Y+3)^2) := by
  have hx₁ : 0<X := by omega
  have hy : 0<Y := by omega
  have hf : X∣D*b+1 := by
    have h₃ : X∣(X*Z+D)*b+1 := by rw [←hB,←he,hu]; exact dvd_mul_right ..
    rw [add_mul,add_assoc] at h₃
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp h₃
  obtain ⟨t,ht⟩ := hf
  rw [mul_comm X] at ht
  have ht₀ := Nat.pos_of_mul_pos_right (show 0<t*X by omega)
  by_cases ht₁ : t=1
  · rw [ht₁,one_mul] at ht;exact .inl (by omega)
  have ht₂ : 1<t := by omega
  have hd₁ := lmono (pow_pos hD 1000) hd
  rw [lpow] at hd₁
  norm_num at hd₁
  obtain ⟨j,w,hj,hw,hj',hw',hvw⟩ := split_general hx hy ht₂ hD ht (hv.symm.trans hB)
  obtain ⟨hr,hr',hs,_⟩ := size_rad hx hy
    (by linarith only [hl,lpos (show 1<X by omega)]) hA hu hv he
  obtain ⟨hj₀,ht₃⟩ := size_general hx hy hl hu (by rw [he,hB]) hz ht ht₂ hj hD hd₁ hj' hs
  have hj₁ := determinant_shift (by omega) hD hd₁ ht₂ hj hw ht hw' hvw h₀ hr' hj₀ ht₃
  have h₃ : Z+D=t*Y*D := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<t-1 by omega)
    rw [←hj',hj₁];ring
  have h₄ : X*Z+D=Y*D*(D*b) := by
    nlinarith only [congrArg (X*·) h₃,congrArg (fun z => Y*D*z) ht,congrArg (·*D) hx]
  have h₅ : V=(D*b)^2 := by
    apply Nat.eq_of_mul_eq_mul_left hy
    rw [←hv,hB,h₄];ring
  have h₆ : X*U=Y*(D*b)^2+1 := by rw [←hu,he,hv,h₅]
  have h₇ := Nat.pos_of_mul_pos_left (show 0<X*U by omega)
  have h₈ := forced_four hx hx₀ ht₂ ht h₆ h₇ h₀ hr ht₃ hl
  subst t
  have h₉ : D*b=4*Y+3 := by omega
  refine .inr ⟨h₉,h₃,?_,by rw [h₅,h₉]⟩
  apply Nat.eq_of_mul_eq_mul_left hx₁
  rw [h₆,h₉,hx];ring

#print axioms classify
end A211384Bridge.Phi
