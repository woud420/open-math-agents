import A211384Track20ShortGap

/-!
# The square of the half gap controls the preceding prime quotient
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
variable {G h L W Y D : ℕ}

theorem gap_collision (h₁ : h*B*B+D=G*Y)
    (h₂ : B=D*W+Y+C) (h₃ : G*C+B*(1+h*Y)=h*B*B) :
    B∣C*(Y+C) := by
  have h₄ : B∣G*C := (Nat.dvd_add_left (dvd_mul_right ..)).mp
    (h₃.symm ▸ (dvd_mul_left B (h*B)))
  have h₅ : B∣G*Y*C := by rw [mul_right_comm];exact dvd_mul_of_dvd_left h₄ _
  rw [←h₁,add_mul] at h₅
  have h₆ := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).mp h₅
  have h₇ := dvd_mul_left B C
  conv_rhs at h₇ => rw [h₂,add_assoc (D*W),mul_add,←mul_assoc C D,mul_comm C D]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₆ _)).mp h₇

theorem gap_bound (hH : 1<H) (hB : 3≤B) (hy : 0<Y)
    (hh : 0<h) (hw : H=G*W)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    B<2*Y^2 ∧ (2*Y≤B → W+Y<B ∧ B^2<G*Y) := by
  by_cases hb : 2*Y≤B
  · obtain ⟨D,C,hD,hC,hc,h₁,h₂,h₃⟩ := gap_residue hH hb hy hB hh hw he hl
    have h₄ := gap_collision h₁ h₂ h₃
    have h₅ := Nat.le_of_dvd (by positivity) h₄
    have h₆ := Nat.mul_le_mul_right W hD
    have h₇ := Nat.mul_le_mul_right B (Nat.mul_le_mul_right B hh)
    simp only [Nat.succ_eq_add_one,zero_add,one_mul] at h₆ h₇
    exact ⟨by nlinarith,fun _ => ⟨by omega,by rw [sq];omega⟩⟩
  exact ⟨by nlinarith,fun h => (hb h).elim⟩

end A211384Track20
#print axioms A211384Track20.gap_collision
#print axioms A211384Track20.gap_bound
