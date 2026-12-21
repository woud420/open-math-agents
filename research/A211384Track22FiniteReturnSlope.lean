import A211384Track22FiniteReturnTraceResult
import A211384Track22InterpPackOrdered

/-!
# A rectangle strictly inside the final window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_slope (h : Prior n) (hz : 96≤z) (hq : 24≤q)
    (hn : q*z<n) :
    a (2*z)*a (2*q) ≤ a (q*(z-1))*a 8 := by
  let u := 2*((z+3)/8)+1
  let v := (q+3)/4
  have hu : 0<u ∧ ¬2∣u ∧ 2*z≤u*8 ∧ u*8≤2*z+14 := by unfold u;omega
  have hv : 0<v ∧ 2*q≤v*8 ∧ v*8≤2*q+6 := by unfold v;omega
  have h₁ := Nat.mul_le_mul hu.2.2.2 hv.2.2
  have h₂ : u*(v*8)≤q*(z-1) := by
    have h₂ := Nat.mul_le_mul_right q hz
    have h₃ := Nat.mul_le_mul_left z hq
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q z]
    apply Nat.le_sub_of_add_le
    linarith
  have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hh := h.product hu.1 hv.1 (by decide : 1<8) (.inl hu.2.1) (Nat.lt_of_le_of_lt h₃ hn)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hu.2.2.1) (term_mono hv.2.1))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono h₂)))

end A211384Rounding
#print axioms A211384Rounding.Prior.return_slope
