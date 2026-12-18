import A211384Track21GcdBinary

/-!
# Simultaneous rises for the cofactors of the odd divisors of l
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_odd_window (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hrx : r*x=l) (hr : 1<r) (ho : ¬2∣r) :
    mult x (q-2)*B ≤ mult x (q-p) ∧ mult x (q-p) ≤ mult x (q-1) ∧
    B*a (x*(q-2))<a (x*(q-1)) := by
  have hl := h.size
  have ht := h.grid_gap.1
  have hp := h.odd
  have ht' : 0<q-p := by omega
  have hr' : 0<r := by omega
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  have h₁ : x<l := by
    rw [←hrx]
    simpa using Nat.mul_lt_mul_of_pos_right hr hx
  have h₂ : mult x (q-p) ≤ mult x (q-1) := by
    rw [h.cofactor.2.1]
    exact mono_product he hx ht (by omega) (by
      by_cases hl' : 2∣l
      · right;omega
      left
      exact fun hh => hl' (hrx ▸ dvd_mul_of_dvd_right hh _))
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h₁ (by omega)) ht')
  have h₃ : mult r (x*(q-p)) ≤ mult r (q-2) := by
    apply le_trans _ (h.monotone (c:=r) (by rw [←hrx];exact Nat.le_mul_of_pos_right _ hx)
      (i:=p-1) le_rfl (by omega) (by omega))
    rw [h.cofactor.1,←hrx,mul_assoc r]
    apply mono_product he hr' (ht.trans (Nat.le_mul_of_pos_left _ hx)) hr' (.inl ho)
    rw [show r*r*(x*(q-p))=r*(r*x)*(q-p) by ring,←hrx]
    exact Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right r hx)).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (show 0<r*x by omega))) ht'
  have h₄ := mono_product he hr' (show 1<q-2 by omega) hx (.inl ho) (by
    rw [hrx,mul_assoc l,←h.cofactor.2.1]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hl)
  have h₅ := h.cap (c:=l) le_rfl (show p≤q-2 by omega) (by omega)
  have h₆ : mult x (q-2)*B ≤ mult x (q-p) := by
    rw [←hrx,scale_factor _ _ (by omega : 0<q-2)] at h₅
    have h₇ := f.left
    rw [←hrx,scale_factor _ _ ht'] at h₇
    apply Nat.le_of_mul_le_mul_left _ (hr'.trans_le (mult_lower (Nat.mul_pos hx ht') r))
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right B
      ((Nat.mul_le_mul_right _ (h₃.trans h₄)).trans h₅)).trans_eq h₇.symm
  refine ⟨h₆,h₂,?_⟩
  rw [mult_eq x (q-2),mult_eq x (q-1),←mul_assoc,mul_comm B]
  exact (Nat.mul_le_mul_right _ (h₆.trans h₂)).trans_lt (Nat.mul_lt_mul_of_pos_left
    (increasing (by omega)) (hx.trans_le (mult_lower (by omega) _)))

end A211384Track20
#print axioms A211384Track20.aligned_odd_window
