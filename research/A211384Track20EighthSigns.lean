import A211384Track20EighthBound

/-!
# Recovering the signed quadratic identity and full congruence
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

theorem eighth_sign (ha : 0<A) (hb₀ : 0<b) (he : B=A*b)
    (hg : G=A^2*U) (hd : F=A^2*f) (hc : C=b*c) (hs : S=A^2*W)
    (h₁ : h*B*B+F=G*Y)
    (h₂ : (B:ℤ)=F*W+Y+σ*C)
    (h₃ : (σ:ℤ)*G*C+B*(1+h*Y)=h*B*B)
    (hσ : σ^2=1) :
    eighthEq A U S c (h*f) σ := by
  have h₄ := congrArg (fun i : ℕ => (i:ℤ)) h₁
  push_cast at h₄
  rw [he,hg,hd] at h₄
  rw [he,hd,hc] at h₂
  rw [he,hg,hc] at h₃
  push_cast at h₂ h₃ h₄
  have ha' : (A:ℤ)≠0 := by exact_mod_cast ha.ne'
  have h₅ : (h:ℤ)*b*b+f=U*Y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha')
    linear_combination h₄
  have h₆ : σ*A*U*c+(1+h*Y)=h*A*b := by
    apply mul_left_cancel₀ (show (A:ℤ)*b≠0 by exact_mod_cast (Nat.mul_pos ha hb₀).ne')
    linear_combination h₃
  have h₇ : (h:ℤ)*f*S-1=σ*c*(A*U-h*b) := by
    rw [hs]
    push_cast
    linear_combination -(h*h₂)-h₆
  have h₈ : ((A:ℤ)*U-h*b)^2+(h*f+U)=A*U*(A*U-h*b-σ*U*c) := by
    linear_combination h*h₅ + U*h₆
  unfold eighthEq
  push_cast
  rw [h₇]
  linear_combination c^2*h₈ +
    (c^2*((A:ℤ)*U-h*b)^2-A*U*c^2*(A*U-h*b))*hσ

theorem eighth_full (he : eighthEq A U S c m σ) (ha : 0<A*U) :
    A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1) := by
  unfold eighthEq at he
  have h₀ : ((A:ℤ)*U)∣((m:ℤ)*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1) := by
    refine ⟨σ*c*(m*S-1-U*c^2)+2*m*S,?_⟩
    linear_combination he
  exact_mod_cast (by rw [Nat.cast_sub (show 1≤A*U from ha), Nat.cast_one,Nat.cast_mul];exact h₀ :
    ((A*U:ℕ):ℤ)∣((m:ℤ)*S)^2+(1+c^2*m)+c^2*U+2*m*S*((A*U-1:ℕ):ℤ))

end A211384Track20
#print axioms A211384Track20.eighth_sign
#print axioms A211384Track20.eighth_full
