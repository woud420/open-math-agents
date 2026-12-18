import A211384Track20LargerFour
import A211384Track20FirstLarge

/-!
# A uniform base bound when neither prime is two or three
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
theorem fit_eight (hp : p.Prime) (hs : 9≤p) (hq : p≤q) :
    ∃ i y : ℕ, 0< i ∧ ¬2∣i ∧ 0<y ∧ q≤ i*2 ∧ p≤y*8 ∧ i*y*8<q*p := by
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_round (by decide : 0<2) q
  let y := (p-1)/8+1
  have hy : p≤y*8 ∧ y*8≤p+7 := by unfold y;omega
  refine ⟨i,y,hi,ho,by omega,ha,hy.1,?_⟩
  rw [mul_assoc]
  by_cases hh : p≤16
  · have hl : 11≤p := by
      by_contra! h
      have : p=9 ∨ p=10 := by omega
      rcases this with rfl|rfl <;> revert hp <;> decide
    have := Nat.mul_le_mul_left q hl
    rw [show y=2 by unfold y;omega]
    omega
  apply (Nat.mul_le_mul_left i hy.2).trans_lt
  have h₁ := Nat.mul_le_mul_right (p+7) (show 2*i≤q+3 by omega)
  have h₂ := Nat.mul_le_mul_left (q-3) (show 17≤p by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h₂
  have h₃ := Nat.mul_le_mul_left p (show 3≤q by omega)
  rw [mul_comm p q,mul_comm p 3] at h₃
  have h₄ : 17*q+3*p≤q*p+51 := by rw [mul_comm 17];omega
  linarith only [h₁,h₄,show 17≤q by omega]

theorem First.five_floor (h : First p q z) (hp : 5≤p) (hq : p≤q) :
    142642<z := by
  have ht := h.outer_floor hq
  have hz := h.hz
  by_contra! hh
  by_cases hl : p≤8
  · have hg := Nat.mul_le_mul_right (q*z) (show 4≤p by omega)
    have h₀ := high_four h.prior ht (by rwa [mul_assoc])
    have h₁ := increasing.monotone hg
    rw [mult_eq,mult_eq p] at h₁
    have hi := h₀.trans (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega)))
    have h₂ := Nat.mul_lt_mul_of_pos_right (hi.trans_lt h.hd) (pos z (by omega))
    rw [←mult_eq] at h₂
    exact h₂.not_ge ((increasing.monotone (Nat.mul_le_mul_right z hl)).trans (eight_cap hz hh))
  obtain ⟨i,y,hi,ho,hy,ha,hb,hc⟩ := fit_eight h.hp (by omega) hq
  have hu : i*y*(4*(2*z))<q*p*z := by
    rw [←mul_assoc 4 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  have ha' : q*z≤ i*(2*z) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ha
  have hb' : p*z≤y*(4*(2*z)) := by rw [←mul_assoc 4 2,←mul_assoc];exact Nat.mul_le_mul_right _ hb
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hu ha' hb' rfl).1
  have h₂ : 4*(i*(2*z))<q*p*z := by
    apply lt_of_le_of_lt _ hu
    rw [show i*y*(4*(2*z))=y*(4*(i*(2*z))) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a z) (high_four h.swap.prior (by omega) h₂.le)
  rw [←mul_assoc 4 2] at h₁
  exact (h₃.trans_lt h₁).not_ge (eight_cap hz hh)

end A211384Track20
#print axioms A211384Track20.fit_eight
#print axioms A211384Track20.First.five_floor
