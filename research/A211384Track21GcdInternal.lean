import A211384Track21GcdRecover

/-!
# First decreases inside the smaller cofactor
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

theorem aligned_row_odd (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hrx : r*x=l) (hr : 1<r) (ho : ¬2∣r) :
    mult r (x*(q-1))*B ≤ mult r (x*(q-p)) ∧
      mult r (x*(q-p)) ≤ mult r (q-1) := by
  have ht := h.grid_gap.1
  have hp := h.odd
  have hl := h.size
  have ht' : 0<q-p := by omega
  have hr' : 0<r := by omega
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  constructor
  · have h₀ := (aligned_odd_window h f he hrx hr ho).2.1
    have h₁ := f.left
    have h₂ := h.quotients.2.2.2.1
    rw [←hrx,scale_factor _ _ ht'] at h₁
    rw [←hrx,scale_factor _ _ (by omega : 0<q-1)] at h₂
    apply Nat.le_of_mul_le_mul_right _ (hx.trans_le (mult_lower ht' x))
    rw [mul_right_comm,h₁,←h₂]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₀)
  apply le_trans _ (h.monotone (c:=r) (by rw [←hrx];exact Nat.le_mul_of_pos_right _ hx)
    (i:=p-1) le_rfl (by omega) (by omega))
  rw [h.cofactor.1,←hrx,mul_assoc r]
  apply mono_product he hr' (ht.trans (Nat.le_mul_of_pos_left _ hx)) hr' (.inl ho)
  rw [show r*r*(x*(q-p))=r*(r*x)*(q-p) by ring,←hrx]
  exact Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right r hx)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (show 0<r*x by omega))) ht'

theorem aligned_internal_first (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hr : r.Prime) (hs : s.Prime) (ho : r≠2) (hy : r*(s*y)=l) :
    let z := y*(q-1)
    mult r (s*z)*B ≤ mult r z ∧ (1<B → First r s z) := by
  intro z
  have ht := h.grid_gap.1
  have hp := h.odd
  have hl := h.size
  have hr₀ : ¬2∣r := by have := hr.eq_two_or_odd;omega
  have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<r*(s*y)))
  have hz : 1<z := lt_of_lt_of_le (by omega : 1<q-1) (Nat.le_mul_of_pos_left _ hy')
  have h₀ := aligned_row_odd h f he hy hr.one_lt hr₀
  have h₁ : r*s*z=l*(l+1)*(q-p) := by
    unfold z
    rw [mul_assoc l,←h.cofactor.2.1,←hy]
    ring
  have h₂ : mult r (q-1) ≤ mult r z := by
    apply mono_product he hr.pos (by omega) hy' (.inl hr₀)
    rw [←h₁,show r*s*z=s*(r*y*(q-1)) by unfold z;ring]
    simpa using Nat.mul_lt_mul_of_pos_right hs.one_lt
      (Nat.mul_pos (Nat.mul_pos hr.pos hy') (show 0<q-1 by omega))
  have h₃ : mult r (s*z)*B ≤ mult r z := by
    rw [show s*z=s*y*(q-1) by unfold z;ring]
    exact (h₀.1.trans h₀.2).trans h₂
  refine ⟨h₃,fun hb => ⟨hr,hs,.inl ho,hz,?_,by rwa [h₁]⟩⟩
  have hh := hr.pos.trans_le (mult_lower (Nat.mul_pos hs.pos (by omega : 0<z)) r)
  exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hb hh) h₃

end A211384Track20
#print axioms A211384Track20.aligned_row_odd
#print axioms A211384Track20.aligned_internal_first
