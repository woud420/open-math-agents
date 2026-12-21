import A211384Track22FiniteReturnLogFifth

/-!
# Counting primes against a fixed exceptional set
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Comparing a product with the product of a short list of exceptions. -/
theorem return_log_tail {S T : Finset Nat}
    (ha : ∀ r ∈ T, r≤u) (hb : ∀ r ∈ S, r∉T → u≤r) :
    u^S.card*(∏ r∈T, r)≤u^T.card*(∏ r∈S, r) := by
  have h₁ : (∏ r∈T \ S, r)≤u^(T \ S).card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun r hr=>ha r (Finset.mem_sdiff.mp hr).1)
  have h₂ : u^(S \ T).card≤∏ r∈S \ T, r := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun r hr=>
      hb r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2)
  have h₃ : S.card=(S \ T).card+(S ∩ T).card :=
    (Finset.card_sdiff_add_card_inter S T).symm
  have h₄ : T.card=(T \ S).card+(S ∩ T).card := by
    rw [Finset.inter_comm];exact (Finset.card_sdiff_add_card_inter T S).symm
  have h₅ : (∏ r∈S, r)=(∏ r∈S \ T, r)*(∏ r∈S ∩ T, r) := by
    rw [←Finset.prod_sdiff (f:=fun r : Nat=>r) (Finset.inter_subset_left (s₁:=S) (s₂:=T))]
    simp
  have h₆ : (∏ r∈T, r)=(∏ r∈T \ S, r)*(∏ r∈S ∩ T, r) := by
    rw [←Finset.prod_sdiff (f:=fun r : Nat=>r) (Finset.inter_subset_right (s₁:=S) (s₂:=T))]
    simp
  rw [h₃,h₄,h₅,h₆,Nat.pow_add,Nat.pow_add,Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm
    (u^(T \ S).card) (u^(S ∩ T).card)]
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm];exact Nat.mul_le_mul h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.return_log_tail
