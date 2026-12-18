import A211384Track20FirstRight

/-!
# Overlapping products to the right of the first prime decrease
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
theorem overlap_round (hz : 1<z) (hp : 4*x≤p) (hq : 3*x≤q) :
    (p*z+2*x)*(q*z+x) ≤ p*q*z*(z+1) := by
  have h₁ := Nat.mul_le_mul_left (q*z) hp
  have h₂ := Nat.mul_le_mul_left (p*z) hq
  have h₃ := Nat.mul_le_mul hp hq
  have h₄ := Nat.mul_le_mul_left (p*q) hz
  linarith only [h₁,h₂,h₃,h₄,Nat.zero_le (x*x)]

theorem odd_round (hx : 0<x) (u : ℕ) :
    ∃ i, 0< i ∧ ¬2∣i ∧ u≤ i*x ∧ i*x<u+2*x := by
  let m := (u+x-1)/(2*x)
  have hm := Nat.div_add_mod (u+x-1) (2*x)
  have hr := Nat.mod_lt (u+x-1) (by omega : 0<2*x)
  have hi : (2*m+1)*x=2*x*m+x := by ring
  refine ⟨2*m+1,by omega,by omega,?_⟩
  change 2*x*m+_=u+x-1 at hm
  omega

theorem First.overlap (h : First p q z) (hz : z<x)
    (hw : (p*z+2*x)*(q*z+x)≤p*q*z*x) :
    factorG p q z*a z<(factorG p q z-1)*a x := by
  have hx := h.hz.trans hz
  obtain ⟨i,hi,ho,hi₀,hi₁⟩ := odd_round (by omega : 0<x) (p*z)
  let j := (q*z-1)/x+1
  have hj : q*z≤j*x ∧ j*x<q*z+x := by
    have h₀ := Nat.div_add_mod (q*z-1) x
    have h₁ := Nat.mod_lt (q*z-1) (by omega : 0<x)
    have h₂ := Nat.mul_pos h.hq.pos (show 0<z by have := h.hz;omega)
    unfold j
    rw [add_mul,one_mul,mul_comm (_/_)]
    omega
  have hj₀ : 0<j := Nat.succ_pos _
  apply (h.right hx hi hj₀ (.inl ho) _ hi₀ hj.1).2
  apply Nat.lt_of_mul_lt_mul_right (a:=x)
  rw [show i*j*x*x=i*x*(j*x) by ring]
  exact (Nat.mul_lt_mul_of_pos_right hi₁ (Nat.mul_pos hj₀ (by omega))).trans_le
    ((Nat.mul_le_mul_left _ hj.2.le).trans hw)

theorem First.adjacent (h : First p q z) (hp : 4*(z+1)≤p) (hq : 3*(z+1)≤q) :
    factorG p q z*a z<(factorG p q z-1)*a (z+1) :=
  h.overlap (by omega) (overlap_round h.hz hp hq)

end A211384Track20
#print axioms A211384Track20.overlap_round
#print axioms A211384Track20.odd_round
#print axioms A211384Track20.First.overlap
#print axioms A211384Track20.First.adjacent
