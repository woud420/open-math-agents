import A211384Track22FiniteSquareSlotSharp
import A211384Track22OriginForce

/-!
# Only two units of credit are needed in the comparison of the preceding row
-/
namespace A211384Rounding

variable {j m u r x y p q z : ℕ}

def SlotCredit (p q z : ℕ) :=
  slots p q z*previousRow p q z*a (z-1) ≤
    slots p q z*(a (p*z-1)*a (q*z-1))+2*previousRow p q z

theorem RowPaid.slot (h : RowPaid p q z) : SlotCredit p q z := by
  unfold SlotCredit
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right ..)

theorem SlotCredit.swap (h : SlotCredit p q z) : SlotCredit q p z := by
  unfold SlotCredit previousRow at *
  rwa [slots_swap,Nat.mul_comm q p,Nat.mul_comm (Q q (z-1)),Nat.mul_comm (a (q*z-1))]

private theorem Peak.slot_credit_one (h : Peak p q z) (hz : 27≤z)
    (hp : p≠2) (hq : q≠2) (hy : 2*(slots p q z+1)≤a (z-1))
    (hl : FallsAt p z (slots p q z)) : SlotCredit p q z := by
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  have hv := lt_index hp' (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hv
  have h₀ := Nat.le_trans (joint_double (by omega : 0<q)) (h.before.halving_binary
    h.pair.right (by omega) (by omega : 26≤z-1) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hv))
  have h₁ := Nat.mul_le_mul_right (a (z-1)) (Nat.mul_le_mul_left (slots p q z)
    (h.ridge_origin (.inl hp)))
  have h₂ := Nat.mul_le_mul_right (a q) (Nat.le_of_lt hl)
  have h₃ := Nat.mul_le_mul (by omega : a (z-1)+1+3*slots p q z≤4*a (z-1)) h₀
  have h₄ := Nat.mul_le_mul_left (Q p (z-1)) h₃
  have h₅ : slots p q z*a (p*q)*a (z-1)≤
      2*(Q p (z-1)*Q q (z-1)*a (z-1)) := by
    linarith
  have h₆ : Q p (z-1)*Q q (z-1)*a (z-1)*a (z-1)≤a (p*z-1)*a (q*z-1) := by
    rw [Nat.mul_assoc (Q p (z-1)*_),Nat.mul_mul_mul_comm,quot,quot]
    exact Nat.mul_le_mul (term_mono (prev_index hp' h.base)) (term_mono (prev_index hq' h.base))
  have h₇ := Nat.mul_le_mul_left (slots p q z) h₆
  unfold SlotCredit previousRow
  linarith

theorem Peak.slot_credit (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hy : 2*(slots p q z+1)≤a (z-1)) : SlotCredit p q z := by
  by_cases hp : p=2
  · subst p; exact (h.row_paid hz).slot
  by_cases hq : q=2
  · subst q; exact (h.symm.row_paid hz).slot.swap
  rcases h.drop_at hz hs hf hj (Nat.le_refl _) with hl|hl
  · exact h.slot_credit_one hz hp hq hy hl
  exact (h.symm.slot_credit_one hz hq hp (by rwa [slots_swap]) (by rwa [slots_swap])).swap

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_credit
