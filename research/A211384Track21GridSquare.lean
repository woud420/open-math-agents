import A211384Track21GcdPure

/-!
# Every proper splitting imposes the full loss at the earlier square
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem grid_square_loss (f : Aligned.Grid l t V B)
    (he : ¬Decrease (l*(l+1)*t)) (ht : 1<t) (hl : 2∣l)
    (hrx : r*x=l) (hr : 1<r) (hx : 0<x) :
    mult x t * mult r (l*t) ≤ V ∧ B*mult r (l*t) ≤ mult r (x*t) := by
  have ht' : 0<t := by omega
  have hl' : 0<l := by rw [←hrx];exact Nat.mul_pos (by omega) hx
  have hxl : x<l := by rw [←hrx];simpa using Nat.mul_lt_mul_of_pos_right hr hx
  let j := r*l+1
  have hj : 0<j := Nat.succ_pos _
  have hj' : ¬2∣j := by
    have : 2∣r*l := dvd_mul_of_dvd_right hl _
    unfold j
    omega
  have hj₀ : r*(l*t)<j*t := by
    rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ht'
  have hj₁ : x*j*t<l*(l+1)*t := by
    apply Nat.mul_lt_mul_of_pos_right _ ht'
    unfold j
    rw [Nat.mul_succ,←mul_assoc,mul_comm x r,hrx,Nat.mul_succ]
    omega
  have h₁ := mono_product he hx ht hj (.inr hj') hj₁
  have h₂ := increasing hj₀
  rw [mult_eq r (l*t)] at h₂
  have h₃ := Nat.mul_le_mul h₁ h₂.le
  rw [←mul_assoc,←mult_eq] at h₃
  rw [mul_assoc,show l*(l+1)*t=(l+1)*(l*t) by ring] at hj₁
  have h₄ := h₃.trans_lt (increasing hj₁)
  rw [mult_eq (l+1) (l*t),f.back] at h₄
  have h₅ : mult x t * mult r (l*t)≤V := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h₄)
  refine ⟨h₅,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (hx.trans_le (mult_lower ht' x))
  rw [←scale_factor _ _ ht',hrx,f.left,mul_comm B,mul_right_comm]
  exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le h₅)

theorem grid_two_falls (f : Aligned.Grid l t V B)
    (he : ¬Decrease (l*(l+1)*t)) (ht : 1<t) (hrx : 2*x=l) (hx : 0<x) :
    B*mult 2 (l*t) ≤ mult 2 (x*t) ∧
      B*mult 2 ((l+1)*(x*t)) ≤ mult 2 (x*t) := by
  have hl : 2∣l := ⟨x,hrx.symm⟩
  refine ⟨(grid_square_loss f he ht hl hrx (by decide) hx).2,?_⟩
  have h₁ := grid_corner_ratio he ht hrx (mul_one (l+1)) (by decide) (by omega)
    hx (by decide) (.inr (by omega)) (by rw [f.left,f.across])
  rwa [one_mul,mul_comm _ B] at h₁

end A211384Track20
#print axioms A211384Track20.grid_square_loss
#print axioms A211384Track20.grid_two_falls
