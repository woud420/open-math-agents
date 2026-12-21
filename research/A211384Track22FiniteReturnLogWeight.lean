import A211384Track22FiniteReturnLogTail

/-!
# Comparing prime contributions to the cost of tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_weight {S T : Finset Nat} {f : Nat → Nat}
    (ha : ∀ r ∈ T, f r≤u) (hb : ∀ r ∈ S, r∉T → u≤f r) :
    u^S.card*(∏ r∈T, f r)≤u^T.card*(∏ r∈S, f r) := by
  have h₁ : (∏ r∈T \ S, f r)≤u^(T \ S).card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun r hr=>ha r (Finset.mem_sdiff.mp hr).1)
  have h₂ : u^(S \ T).card≤∏ r∈S \ T, f r := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun r hr=>
      hb r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2)
  have h₃ : S.card=(S \ T).card+(S ∩ T).card :=
    (Finset.card_sdiff_add_card_inter S T).symm
  have h₄ : T.card=(T \ S).card+(S ∩ T).card := by
    rw [Finset.inter_comm];exact (Finset.card_sdiff_add_card_inter T S).symm
  have h₅ : (∏ r∈S, f r)=(∏ r∈S \ T, f r)*(∏ r∈S ∩ T, f r) := by
    rw [←Finset.prod_sdiff (f:=f) (Finset.inter_subset_left (s₁:=S) (s₂:=T))]
    simp
  have h₆ : (∏ r∈T, f r)=(∏ r∈T \ S, f r)*(∏ r∈S ∩ T, f r) := by
    rw [←Finset.prod_sdiff (f:=f) (Finset.inter_subset_right (s₁:=S) (s₂:=T))]
    simp
  rw [h₃,h₄,h₅,h₆,Nat.pow_add,Nat.pow_add,Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm
    (u^(T \ S).card) (u^(S ∩ T).card)]
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm];exact Nat.mul_le_mul h₁ h₂)

theorem return_log_budget {S T : Finset Nat} (ha : ∀ r ∈ T, r^7≤u)
    (hb : ∀ r ∈ S, r∉T → u≤r^7)
    (ht : 3^5*2^8*u^T.card≤(s-1)^8*(s^7*(∏ r∈T, r)^7)) (hu : 0<u) :
    3^5*2^8*u^S.card≤(s-1)^8*(s^7*(∏ r∈S, r)^7) := by
  have hh := return_log_weight (f:=fun r=>r^7) ha hb
  rw [Finset.prod_pow,Finset.prod_pow] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=T.card) hu)
  have hi := Nat.mul_le_mul_right (u^S.card) ht
  rw [Nat.mul_right_comm (3^5*2^8),Nat.mul_assoc ((s-1)^8)] at hi
  rw [Nat.mul_assoc ((s-1)^8),Nat.mul_assoc (s^7)]
  rw [Nat.mul_assoc (s^7),Nat.mul_comm ((∏ r ∈ T, r)^7) (u^S.card)] at hi
  rw [Nat.mul_comm ((∏ r ∈ S, r)^7) (u^T.card)]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))

end A211384Rounding
#print axioms A211384Rounding.return_log_weight
#print axioms A211384Rounding.return_log_budget
