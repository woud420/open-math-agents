import A211384Track22RecoverTwice

/-!
# Summing the square decay over all larger primes in natural numbers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem ledger_step {A F G : ℕ} (hj : 0 < j) (hh : j*F+A ≤ j*A)
    (hg : (j+1)^2*G ≤ A) : (j+1)*(F+G)+A ≤ (j+1)*A := by
  have hl := Nat.mul_le_mul_left (j+1) hh
  have ht : j*((j+1)*G) ≤ A := by
    rw [Nat.pow_two,Nat.mul_assoc] at hg
    exact (Nat.mul_le_mul_right _ (Nat.le_succ j)).trans hg
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm j (j+1) F,
    Nat.mul_left_comm j (j+1) A]
  rw [Nat.mul_add,Nat.add_mul j 1 A,Nat.one_mul] at hl
  omega

theorem ledger_sum {A : ℕ} {F : ℕ → ℕ} (hj : 0 < j)
    (hh : ∀ r, 2 ≤ r → r ≤ j → r^2*F r ≤ A) :
    j*(∑ r ∈ Icc 2 j, F r)+A ≤ j*A := by
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h₁ := ih (fun r hr ht => hh r hr (by omega))
    have h₂ := hh (j+1) (by omega) (by omega)
    rw [show Icc 2 (j+1) = insert (j+1) (Icc 2 j) by
      ext r; simp only [mem_insert,mem_Icc];omega,
      sum_insert (by simp),Nat.add_comm (F (j+1))]
    exact ledger_step hj h₁ h₂

theorem ledger_total {A : ℕ} {F : ℕ → ℕ} (hj : 0 < j)
    (hh : ∀ r, 2 ≤ r → r ≤ j → 8*(r^2)*(F r) ≤ A) :
    8*(∑ r ∈ Icc 2 j, F r) ≤ A := by
  have hb := ledger_sum (F:=fun r => 8*F r) (A:=A) hj (fun r hr ht => by
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    exact hh _ hr ht)
  rw [←Finset.mul_sum] at hb
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) hb) hj

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ledger_step
#print axioms A211384Rounding.LastFall.ledger_sum
#print axioms A211384Rounding.LastFall.ledger_total
