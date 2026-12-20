import A211384Track22FiniteSquareBinaryMiss

/-!
# A simultaneous doubling grid without an even-even comparison
-/
namespace A211384Rounding

open Finset
variable {z r w n i j m k d H L x y : ℕ}

def BinaryGrid (r z L : ℕ) := ∀ i, 0< i → i≤L → Q 2 (i*z)=r

theorem BinaryCap.select (h : BinaryCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hH : L*(r*r)<H)
    (hw : 2*H*(L*z)≤w) (hl : 2*w<n) :
    ∃ y, 1<y ∧ L*y≤w ∧ BinaryGrid r y L := by
  let S := fun i => (range H).filter (fun j=>Q 2 ((H+j+1)*(i*z))≠r)
  let E := (Ioc 0 L).biUnion S
  have ha : E.card≤∑ i∈Ioc 0 L, r*r := by
    apply Nat.le_trans card_biUnion_le
    apply sum_le_sum
    intro i hi
    obtain ⟨hi',hh⟩ := mem_Ioc.mp hi
    exact h.miss_count hn hz hr hi' (by omega : 0<H)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z hh)) hw) hl
  rw [sum_const,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at ha
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card<(range H).card by rw [card_range];omega)
  rw [mem_range] at hj
  have hv := Nat.le_mul_of_pos_left z (by omega : 0<H+j+1)
  refine ⟨(H+j+1)*z,by omega,?_,?_⟩
  · rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : H+j+1≤2*H)) hw
  intro i hi ht
  rw [Nat.mul_left_comm]
  apply Classical.byContradiction
  intro he
  exact hj' (mem_biUnion.mpr ⟨i,mem_Ioc.mpr ⟨hi,ht⟩,mem_filter.mpr ⟨mem_range.mpr hj,he⟩⟩)

theorem BinaryGrid.power (h : BinaryGrid r z L)
    (hi : 0< i) (hl : 2^j*i≤L) : a (2^j*(i*z))=r^j*a (i*z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hl
    have hu := h _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=j)) hi) (by omega)
    rw [Nat.mul_assoc] at hu
    rw [Nat.pow_succ',Nat.mul_assoc,←quot 2,hu,ih (by omega),Nat.pow_succ',Nat.mul_assoc]

end A211384Rounding
#print axioms A211384Rounding.BinaryCap.select
#print axioms A211384Rounding.BinaryGrid.power
