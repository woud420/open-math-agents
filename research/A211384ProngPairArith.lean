import A211384ProngFirstStep

/-!
# Classification of short exact pairs without a prime-power hypothesis

For g=mF and z=u−v, the lower quotient is
K=z m² F+(z+2)m. The bound K F≤9(F+1)² forces z m²≤9,
leaving just two forms of the constant term.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem pair_shape {m z F K : ℕ}
    (hm : 0< m) (hz : 0<z) (hf : 32≤F)
    (hk : K=(z*(m*F+1)+2)*m)
    (hb : K*F≤9*(F+1)^2) :
    ∃ α, 1≤α ∧ (K=α*(F+1)+2 ∧ (α=1 → m=1 ∧ z=1) ∨
      K=α*(F+1) ∧ (α=8 ∨ α=9) ∧ (α=9 → m=3 ∧ z=1)) := by
  let α := z*m^2
  have h₀ : K=α*F+(z+2)*m := by rw [hk];unfold α;ring
  have h₁ : α≤9 := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_right (F^2) (show 10≤α by omega)
    have h₃ := Nat.mul_le_mul_right F (show α*F≤K by omega)
    nlinarith only [hf,hb,h₂,h₃,Nat.mul_le_mul_right F hf]
  have h₂ : m^2≤9 := (Nat.le_mul_of_pos_left _ hz).trans h₁
  have h₃ : m≤3 := by nlinarith
  refine ⟨α,show 0<α by unfold α;positivity,?_⟩
  unfold α at h₀ h₁ ⊢
  interval_cases m
  · left
    simp only [one_pow,mul_one] at h₀ ⊢
    exact ⟨by rw [mul_add,mul_one];omega,fun h => ⟨trivial,h⟩⟩
  · simp only [show (2:ℕ)^2=4 by decide] at h₀ h₁ ⊢
    rw [mul_add (z*4) F 1,mul_one]
    rcases (show z=1 ∨ z=2 by omega) with h|h <;> omega
  · simp only [show (3:ℕ)^2=9 by decide] at h₀ h₁ ⊢
    rw [mul_add (z*9) F 1,mul_one]
    right;exact ⟨by omega,.inr (by omega),fun _ => ⟨trivial,by omega⟩⟩

theorem pair_unique {α F K L D : ℕ}
    (ha : 1≤α) (hf : 32≤F) (hf' : 3∣F) (hl : 3∣L)
    (hd : 2≤D) (hd' : D≤3*(F+1))
    (he : L*(F+1)=K*F+1+D)
    (ht : L*(F+1)∣D^2-1)
    (hk : K=α*(F+1)+2 ∨ K=α*(F+1) ∧ (α=8 ∨ α=9)) :
    L=α*F+3 ∧ (K=α*(F+1)+2 → α=1) ∧ (K=α*(F+1) → α=9) := by
  have h₀ := dvd_mul_of_dvd_right hf' α
  have h₁ : α*(F+1)*F≤K*F := Nat.mul_le_mul_right _ (by rcases hk with h|h <;> omega)
  have h₂ : K*F≤(α*(F+1)+2)*F := Nat.mul_le_mul_right _ (by rcases hk with h|h <;> omega)
  have h₃ : L=α*F+3 := by
    have h₄ : α*F<L := Nat.lt_of_mul_lt_mul_right
      (show α*F*(F+1)<L*(F+1) by rw [mul_right_comm];omega)
    by_contra! h
    have h₅ := Nat.mul_le_mul_right (F+1) (show α*F+6≤L by omega)
    nlinarith only [h₅,h₂,he,hd',hf]
  refine ⟨h₃,?_,?_⟩
  · intro h
    have h₄ : D=F+2 := by rw [h,h₃] at he;nlinarith only [he]
    have h₅ : D^2-1=(F+3)*(F+1) := by
      rw [h₄,show (F+2)^2=(F+3)*(F+1)+1 by ring,Nat.add_sub_cancel]
    rw [h₅] at ht
    have h₆ := Nat.le_of_dvd (by omega : 0<F+3) (Nat.dvd_of_mul_dvd_mul_right
      (by omega : 0<F+1) ht)
    by_contra! hh
    have := Nat.mul_le_mul_right F (show 2≤α by omega)
    omega
  intro h
  have h₄ : D=3*F+2 := by rw [h,h₃] at he;nlinarith only [he]
  have h₅ : D^2-1=(9*F+3)*(F+1) := by
    rw [h₄,show (3*F+2)^2=(9*F+3)*(F+1)+1 by ring,Nat.add_sub_cancel]
  rw [h₅] at ht
  have h₆ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0<F+1) ht
  by_contra! hh
  have h₇ : α=8 := by rcases hk with h|h <;> omega
  rw [h₇] at h₃
  have h₈ := Nat.le_of_dvd (show 0<9*F+3-L by omega) (Nat.dvd_sub h₆ dvd_rfl)
  omega

#print axioms pair_shape
#print axioms pair_unique
end A211384Prong
