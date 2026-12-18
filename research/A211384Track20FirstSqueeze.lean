import A211384Track20FirstRounded

/-!
# Simultaneous integer intervals in both rows at a later base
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
theorem First.later (h : First p q z) (hx : 1<x) (hi : 0< i) (hy : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z) (hb : q*z≤y*x) :
    mult i x < mult p (q*z) := by
  have h₁ := mono_product h.prior hi hx hy ho hu
  rw [mul_assoc i y] at hu
  have h₂ := increasing hu
  rw [mul_assoc p q,mult_eq i (y*x),mult_eq p (q*z)] at h₂
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul h₁ (increasing.monotone hb)).trans_lt h₂)

theorem First.squeeze (h : First p q z) (hz : z<x) (hi : 0< i) (hy : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z< i*x) (hb : q*z≤y*x) :
    a (p*z)/a x < mult i x ∧ mult i x < mult p (q*z) ∧
    (lost p q z+1)*a x < mult p z*(a x-a z) := by
  have hs := h.later (h.hz.trans hz) hi hy ho hu hb
  have ht := increasing ha
  rw [mult_eq i x] at ht
  refine ⟨(Nat.div_lt_iff_lt_mul (pos _ (by omega))).mpr ht,hs,?_⟩
  rw [mult_eq p z] at ht
  have h₀ : lost p q z+1+mult i x≤ mult p z := by
    have := h.hd
    unfold lost
    omega
  have h₁ := Nat.mul_le_mul_right (a x) h₀
  rw [add_mul] at h₁
  rw [Nat.mul_sub]
  omega

end A211384Track20
#print axioms A211384Track20.First.later
#print axioms A211384Track20.First.squeeze
