import A211384Track21RatioOdd
import A211384Track21GcdTwin

/-!
# Odd jump certificates for descent and the aligned prime gap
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


theorem First.odd_support (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z)
    (ho : ¬2∣z) (hw : z≤15000000) (hs : z.primeFactors.card≤2) :
    Bad z ∧ Earlier (p*q*z) := by
  apply (h.ratio_descent hz hc hr hp hq).resolve_right
  intro hh
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  have h₁ : z<p*q*z := by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega)
  exact hs.not_gt (odd_jump_three h.prior h₁ (by omega) ho hh.2.1 hw)

theorem First.even_support (h : First p q z) (hl : 2*(z+1)≤p) (hu : z+1≤q)
    (hr : 2*upperG p q z≤factorG p q z) (ho : 2∣z)
    (hw : z<15000000) : 3≤(z+1).primeFactors.card := by
  have hz := h.hz
  have h₀ := (Nat.le_mul_of_pos_right p h.hq.pos).trans
    (Nat.le_mul_of_pos_right _ (show 0<z by omega))
  exact odd_jump_three h.prior (by omega : z+1<p*q*z) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel];exact (h.right_jump hl hu hr).1) (by omega)

theorem aligned_short_support (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hw : q-p<l) (hx : q-p<15000000) :
    3≤(q-p+1).primeFactors.card := by
  have ht := h.grid_gap.1
  have hj := (aligned_odd_jump h f he hb hw).2.2.1
  have hu : q-p+1<l*(l+1)*(q-p) := by
    have h₀ := Nat.le_mul_of_pos_left (l+1) h.size
    have h₁ := Nat.le_mul_of_pos_right (l*(l+1)) (show 0<q-p by omega)
    omega
  have ho : ¬2∣q-p+1 := by
    have := h.odd
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    omega
  exact odd_jump_three he hu (by omega) ho
    (by rw [Nat.add_sub_cancel];exact (Nat.mul_le_mul_right _ hb).trans_lt hj) (by omega)

end A211384Track20
#print axioms A211384Track20.First.odd_support
#print axioms A211384Track20.First.even_support
#print axioms A211384Track20.aligned_short_support
