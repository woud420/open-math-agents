import A211384Track20ShortExponent

/-!
# A congruence modulo the full power AU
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

theorem fifth_mod (ha : 0<A) (hb : 0<b) (he : B=A*b) (hg : G=A^2*U)
    (hd : F=A^2*f) (hc : C=b*c) (hs : S=A^2*W)
    (h₁ : h*B*B+F=G*Y) (h₂ : B=F*W+Y+C) (h₃ : G*C+B*(1+h*Y)=h*B*B)
    (hm : m=h*f) (hu : 0<U) :
    A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1) := by
  have h₄ : h*b*b+f=U*Y := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ha 2)
    rw [hg,he,hd] at h₁
    linarith only [h₁]
  have h₅ : 1+A*U*c=h*(S*f+b*c) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    rw [he,hg,hc] at h₃
    rw [he,hd,hc] at h₂
    rw [hs]
    have h₆ := congrArg (fun t => h*A*b*t) h₂
    linarith only [h₆,h₃]
  have h₆ : A*U*c+(1+h*Y)=h*A*b := by
    rw [he,hd,hc] at h₂
    rw [hs] at h₅
    linarith only [h₅,congrArg (h*·) h₂]
  have h₇ : (h*b)^2+m+U=A*U*(h*b-U*c) := by
    rw [show A*U*(h*b-U*c)=A*U*(h*b)-A*U*(U*c) from Nat.mul_sub ..,hm]
    have h₈ : (h*b)^2+h*f+U+A*U*(U*c)=A*U*(h*b) := by
      linarith only [congrArg (h*·) h₄,congrArg (U*·) h₆]
    omega
  have h₈ : 0<A*U := Nat.mul_pos ha hu
  have h₉ : ((h:ZMod (A*U))*b)^2+m+U=0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (A*U))) h₇
    rw [Nat.cast_mul, ZMod.natCast_self,zero_mul] at h
    push_cast at h
    exact h
  have h₁₀ : 1-(m:ZMod (A*U))*S=h*b*c := by
    have h' := congrArg (fun x : ℕ => (x : ZMod (A*U))) h₅
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at h'
    rw [hm]
    push_cast at h' ⊢
    linear_combination h'
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₈,ZMod.natCast_self]
  push_cast
  calc
    _ = (1-(m:ZMod (A*U))*S)^2+c^2*(m+U) := by ring
    _ = c^2*((h*b)^2+m+U) := by rw [h₁₀];ring
    _ = 0 := by rw [h₉,mul_zero]

end A211384Track20
#print axioms A211384Track20.fifth_mod
