import A211384ABCPhiDet

/-!
# Height estimates for the two linear forms

When X³ ≤ A < X^(100/33), each cofactor in the factorization
B = (XZ+1)(tX−1) has tightly constrained size if Z≥X.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8000

variable {A B X Y Z V U t b j : ℕ}

theorem size_rad (hx : X=Y+1) (hy : 0<Y) (hl : 300*L 2≤L X)
    (hA : Fourth A B X Y) (hu : A=X*U) (hv : B=Y*V) (he : A=B+1) :
    20*L (radical U)≤11*L X ∧ 20*L (radical V)≤11*L X ∧
    33*L U≤67*L X ∧ 33*L V≤68*L X := by
  obtain ⟨hs,i,k,u,v,hi,hk,hup,hvp,ha,hb,ht⟩ := hA
  have hx₀ : 0<X := by omega
  have hu₁ := Nat.eq_of_mul_eq_mul_left hx₀ (hu.symm.trans ha)
  have hv₁ := Nat.eq_of_mul_eq_mul_left hy (hv.symm.trans hb)
  have hu₀ : 0<U := by rw [hu₁];positivity
  have hv₀ : 0<V := by rw [hv₁];positivity
  have hB : 0<B := by rw [hv];positivity
  have h₀ := lmono (pow_pos (show 0<A by omega) 99) hs.le
  have h₁ := lmono hB (show B≤A by omega)
  have h₂ := lmono (pow_pos (Nat.mul_pos hup hvp) 40) ht.le
  have h₃ := lmono hx₀ (show X≤2*Y by omega)
  rw [lpow,lpow,hu,lmul hx₀ hu₀] at h₀
  rw [hu,hv,lmul hy hv₀,lmul hx₀ hu₀] at h₁
  rw [lpow,lmul hup hvp] at h₂
  rw [lmul (by decide) hy] at h₃
  norm_num at h₀ h₂
  have h₄ := lpos (show 1<X by omega)
  have h₅ : 0≤L u := Real.log_nonneg (by exact_mod_cast hup)
  have h₆ : 0≤L v := Real.log_nonneg (by exact_mod_cast hvp)
  have h₇ : 33*L U≤67*L X := by linarith only [h₀]
  have h₈ : 33*L V≤68*L X := by linarith only [h₇,h₁,h₃,hl,h₄]
  exact ⟨fourth_rad hi hup hu₁ (by linarith only [h₇,h₄]) (by linarith only [h₂,h₆]) (by omega),
    fourth_rad hk hvp hv₁ h₈ (by linarith only [h₂,h₅]) (by omega),h₇,h₈⟩

theorem size_coeff (hx : X=Y+1) (hy : 0<Y) (hl : 300*L 2≤L X)
    (hu : A=X*U) (he : A=(X*Z+1)*b+1) (hz : X≤Z)
    (hb : b+1=t*X) (ht : 1<t) (hj : 0<j)
    (hj' : Y*j=(t-1)*(Z+1)) (hs : 33*L U≤67*L X) :
    25*L j≤L X ∧ 25*L t≤L X := by
  have hx₀ : 0<X := by omega
  have hz₀ : 0<Z := by omega
  have ht₀ : 0<t := by omega
  have h₂ : X*Z*(t*X)≤2*(X*U) := by
    have h₃ := Nat.mul_le_mul_right (X*Z) (show 1≤b by
      have := Nat.le_mul_of_pos_right t hx₀;omega)
    nlinarith only [hu,he,congrArg (fun z => X*Z*z) hb,h₃]
  have h₃ : X*(Z*t) ≤ 2*U := by
    apply Nat.le_of_mul_le_mul_left _ hx₀
    exact (le_of_eq (by ring : X*(X*(Z*t))=X*Z*(t*X))).trans (h₂.trans_eq (by ring))
  have h₄ := lmono (Nat.mul_pos hx₀ (Nat.mul_pos hz₀ ht₀)) h₃
  have hu₀ : 0<U := Nat.pos_of_mul_pos_left (show 0<X*U by omega)
  rw [lmul hx₀ (Nat.mul_pos hz₀ ht₀),lmul hz₀ ht₀,lmul (by decide) hu₀] at h₄
  have h₅ : X*j≤2*(Z*t) := by
    have h₅ := Nat.mul_le_mul_right j (show X≤2*Y by omega)
    have h₆ : t≤Z+1 := by
      by_contra! hn
      have h₇ := lmono hz₀ (show Z≤t by omega)
      have := lmono hx₀ hz
      linarith only [h₄,h₇,hl,hs,this,lpos (show 1<X by omega)]
    have h₇ : t=t-1+1 := by omega
    nlinarith only [h₅,hj',h₆,congrArg (Z*·) h₇,h₇]
  have h₆ := lmono (Nat.mul_pos hx₀ hj) h₅
  rw [lmul hx₀ hj,lmul (by decide) (Nat.mul_pos hz₀ ht₀),lmul hz₀ ht₀] at h₆
  have h₇ := lmono hx₀ hz
  have h₈ := lpos (show 1<X by omega)
  constructor <;> linarith only [h₄,hl,hs,h₆,h₇,h₈]

#print axioms size_coeff
end A211384Bridge.Phi
