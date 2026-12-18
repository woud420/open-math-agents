import A211384Track20ShortUpper

/-!
# The shared residue for gaps on the upper side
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
variable {G h W Y F A b c f U m S T : ℕ}

theorem upper_mod (ha : 0<A) (hb : 0<b) (he : B=A*b) (hg : G=A^2*U)
    (hd : F=A^2*f) (hc : C=b*c) (hs : S=A^2*W)
    (h₁ : h*B*B+F=G*Y) (h₂ : C=F*W+T) (h₃ : G*C=B*(1+h*T))
    (hm : m∣S) (hu : m∣U) :
    m∣1+c^2*(h*f) := by
  have h₄ : h*b*b+f=U*Y := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ha 2)
    rw [hg,he,hd] at h₁
    linarith only [h₁]
  have h₅ : 1+h*(b*c)=h*(S*f)+A*U*c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    rw [he,hg,hc] at h₃
    rw [hd,hc] at h₂
    rw [hs]
    have h₆ := congrArg (fun t => h*A*b*t) h₂
    linarith only [h₆,h₃]
  have h₆ := (ZMod.natCast_eq_zero_iff ..).mpr hu
  have h₇ := (ZMod.natCast_eq_zero_iff ..).mpr hm
  have h₈ := congrArg (fun t : ℕ => (t : ZMod m)) h₅
  have h₉ := congrArg (fun t : ℕ => (t : ZMod m)) h₄
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,h₆,h₇,mul_zero,zero_mul,
    add_zero] at h₈ h₉
  have h₁₀ := eq_neg_of_add_eq_zero_right h₈
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  calc
    _ = ((h:ZMod m)*(b*c))^2+c^2*(h*f) := by rw [h₁₀,neg_sq,one_pow]
    _ = c^2*h*(h*b*b+f) := by ring
    _ = 0 := by rw [h₉,mul_zero]

end A211384Track20
#print axioms A211384Track20.upper_mod
