import A211384Track20FirstBoth

/-!
# An overlap at the first integer base supporting the odd multiplier p minus two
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
def fitBase (p z : ℕ) := (p*z-1)/(p-2)+1

theorem fit_lower (hz : 1<z) (hp : 3≤p) :
    p*z≤(p-2)*fitBase p z ∧ (p-2)*fitBase p z<p*z+(p-2) ∧
    z<fitBase p z := by
  have h₁ := Nat.div_add_mod (p*z-1) (p-2)
  have h₂ := Nat.mod_lt (p*z-1) (by omega : 0<p-2)
  have h₃ := Nat.mul_pos (show 0<p by omega) (show 0<z by omega)
  have h₄ : p*z≤(p-2)*fitBase p z ∧ (p-2)*fitBase p z<p*z+(p-2) := by
    rw [fitBase,mul_add,mul_one]
    omega
  refine ⟨h₄.1,h₄.2,?_⟩
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right
    (by omega : p-2<p) (by omega : 0<z)).trans_le h₄.1)

theorem fit_scale (hz : 1<z) (hp : 3≤p) (hq : p≤q) :
    ∃ y : ℕ, 0<y ∧ q*z≤y*fitBase p z ∧ (p-2)*y*fitBase p z<p*q*z := by
  obtain ⟨_,ha,hb⟩ := fit_lower hz hp
  let x := fitBase p z
  have hx : 0<x := by unfold x;omega
  let y := (q*z-1)/x+1
  have hy : q*z≤y*x ∧ y*x<q*z+x := by
    have h₁ := Nat.div_add_mod (q*z-1) x
    have h₂ := Nat.mod_lt (q*z-1) hx
    have h₃ := Nat.mul_pos (show 0<q by omega) (show 0<z by omega)
    rw [show y*x=x*((q*z-1)/x)+x by unfold y;ring]
    omega
  refine ⟨y,Nat.succ_pos _,hy.1,?_⟩
  rw [mul_assoc]
  apply (Nat.mul_lt_mul_of_pos_left hy.2 (by omega : 0<p-2)).trans_le
  change (p-2)*x<p*z+_ at ha
  rw [mul_add,Nat.sub_mul p 2 (q*z)]
  have h₁ := Nat.mul_le_mul_right z hq
  have h₂ := Nat.le_mul_of_pos_right q (show 0<z by omega)
  have h₃ := Nat.mul_le_mul_right (q*z) (show 2≤p by omega)
  rw [mul_assoc p q]
  omega

end A211384Track20
#print axioms A211384Track20.fit_lower
#print axioms A211384Track20.fit_scale
