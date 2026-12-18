import A211384Track20FirstFloor

/-!
# Removing the upper bound on both prime scales using an overlap at six times the base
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
theorem fit_six (hp : p.Prime) (hs : 7≤p) (hq : p≤q) (hl : 17≤q) :
    ∃ i y : ℕ, 0< i ∧ ¬2∣i ∧ 0<y ∧ q≤ i*2 ∧ p≤y*6 ∧ i*y*6<q*p := by
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_round (by decide : 0<2) q
  let y := (p-1)/6+1
  have hy : p≤y*6 ∧ y*6≤p+5 := by unfold y;omega
  refine ⟨i,y,hi,ho,by omega,ha,hy.1,?_⟩
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left i hy.2).trans_lt
  by_cases hh : p=7
  · by_cases h : 19≤q
    · rw [hh];omega
    have he : q=17 ∨ q=18 := by omega
    rcases he with rfl|rfl <;> rw [hh] <;> omega
  have ht : 9≤p := by
    by_contra! h
    rw [show p=8 by omega] at hp
    exact (by decide : ¬Nat.Prime 8) hp
  have h₁ := Nat.mul_le_mul_right (p+5) (show 2*i≤q+3 by omega)
  have h₂ := Nat.mul_le_mul_left (q-3) ht
  rw [Nat.sub_mul,Nat.sub_mul] at h₂
  have h₃ := Nat.mul_le_mul_left p (show 3≤q by omega)
  rw [mul_comm p q,mul_comm p 3] at h₃
  have h₄ : 9*q+3*p≤q*p+27 := by rw [mul_comm 9];omega
  linarith only [h₁,h₄,hl]

theorem First.large_pair (h : First p q z) (hp : 7≤p) (hq : p≤q) :
    10989<z := by
  have ht := h.seven hp hq
  by_contra! hh
  have hl : 17≤q := by
    by_contra! h'
    have := Nat.mul_le_mul (show q≤16 by omega) hh
    omega
  obtain ⟨i,y,hi,ho,hy,ha,hb,hc⟩ := fit_six h.hp hp hq hl
  have hz := h.hz
  have hu : i*y*(3*(2*z))<q*p*z := by
    rw [←mul_assoc 3 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  have ha' : q*z≤ i*(2*z) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ha
  have hb' : p*z≤y*(3*(2*z)) := by rw [←mul_assoc 3 2,←mul_assoc];exact Nat.mul_le_mul_right _ hb
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hu ha' hb' rfl).1
  have h₂ : 3*(i*(2*z))<q*p*z := by
    apply lt_of_le_of_lt _ hu
    rw [show i*y*(3*(2*z))=y*(3*(i*(2*z))) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a z) (high_triple h.swap.prior (by omega) h₂)
  rw [←mul_assoc 3 2] at h₁
  exact (h₃.trans_lt h₁).not_ge (six_cap hz hh)

end A211384Track20
#print axioms A211384Track20.fit_six
#print axioms A211384Track20.First.large_pair
