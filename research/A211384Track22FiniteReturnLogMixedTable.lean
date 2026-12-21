import A211384Track22FiniteReturnLogMixedRound

/-!
# Prime factor budgets with projected columns
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_mix_budget {S T : Finset Nat} (ha : ∀ r ∈ T, r^7≤u)
    (hb : ∀ r ∈ S, r∉T → u≤r^7)
    (ht : 4^5*2^8*u^T.card≤(s-1)^8*(s^7*(∏ r∈T, r)^7)) (hu : 0<u) :
    4^5*2^8*u^S.card≤(s-1)^8*(s^7*(∏ r∈S, r)^7) := by
  have hh := return_log_weight (f:=fun r=>r^7) ha hb
  rw [Finset.prod_pow,Finset.prod_pow] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=T.card) hu)
  have hi := Nat.mul_le_mul_right (u^S.card) ht
  rw [Nat.mul_right_comm (4^5*2^8),Nat.mul_assoc ((s-1)^8)] at hi
  rw [Nat.mul_assoc ((s-1)^8),Nat.mul_assoc (s^7)]
  rw [Nat.mul_assoc (s^7),Nat.mul_comm ((∏ r ∈ T, r)^7) (u^S.card)] at hi
  rw [Nat.mul_comm ((∏ r ∈ S, r)^7) (u^T.card)]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))

def returnMixTable (s k t : Nat) (T : Finset Nat) :=
  4^5*2^8*((2^5*3^(5*k)))^T.card≤(s-1)^8*(s^7*(∏ r∈T, r)^7) ∧
  (2^5*3^(5*k))≤t^7 ∧ (∀ r∈T, r^7≤(2^5*3^(5*k))) ∧
  (∀ r∈Finset.range t, Nat.Prime r → s<r → r∈T)

theorem returnMixTable.budget {S T : Finset Nat}
    (h : returnMixTable s k t T) (hr : ∀ r∈S, Nat.Prime r ∧ s<r) :
    4^5*2^8*((2^5*3^(5*k)))^S.card ≤ (s-1)^8*(s^7*(∏ r∈S, r)^7) := by
  refine return_mix_budget h.2.2.1 ?_ h.1 (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  intro r hd hh
  obtain ⟨hp,hl⟩ := hr r hd
  have ht : t≤r := Nat.le_of_not_lt fun hi=>hh (h.2.2.2 r (Finset.mem_range.mpr hi) hp hl)
  exact Nat.le_trans h.2.1 (Nat.pow_le_pow_left ht _)

set_option maxHeartbeats 3000000 in
theorem return_mix_table :
    returnMixTable 37 5 83 {41,43,47,53,59,61,67,71,73,79} ∧
    returnMixTable 79 6 182 {83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181} ∧
    returnMixTable 223 7 399 {227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397} := by
  unfold returnMixTable
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.return_mix_budget
#print axioms A211384Rounding.returnMixTable.budget
#print axioms A211384Rounding.return_mix_table
