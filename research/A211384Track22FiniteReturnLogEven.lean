import A211384Track22FiniteReturnLogCost

/-!
# Paying for all binary costs at an even base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_even {S : Finset Nat} (hz : 1140≤z)
    (hp : 2*(∏ r∈S, r)≤z) (hr : ∀ r∈S, Nat.Prime r ∧ 2<r) :
    ∃ t, z-1≤2^t*(2-1) ∧ 3^(1+(Nat.log 2 2+1)*S.card+t)≤z^3 := by
  change ∃ t, z-1≤2^t*(2-1) ∧ 3^(1+2*S.card+t)≤z^3
  by_cases hm : S.card≤3
  · apply return_log_round (by decide) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0<3^(5*2)) hm)) (Nat.le_trans (by decide)
        (Nat.mul_le_mul_left ((2-1)^8) (Nat.pow_le_pow_left hz 7)))
  have ht := return_log_tail (u:=11) (S:=S) (T:={3,5,7,11}) (by decide) (by
    intro r h hh
    obtain ⟨h₁,h₂⟩ := hr _ h
    have hv : ∀ r∈Finset.range 11, Nat.Prime r → 2<r → r∈({3,5,7,11} : Finset Nat) := by
      decide +kernel
    exact Nat.le_of_not_lt fun hu=>hh (hv r (Finset.mem_range.mpr hu) h₁ h₂))
  change 11^S.card*1155≤11^4*(∏ r∈S, r) at ht
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤S.card)
  rw [hl,Nat.pow_add,Nat.mul_assoc] at ht
  have hv := Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.le_of_mul_le_mul_left ht (by decide : 0<11^4))) hp
  rw [hl]
  by_cases hx : l=0
  · subst l
    have hy : 2310≤z := by omega
    by_cases hw : z≤4097
    · refine ⟨12,by omega,?_⟩
      exact Nat.le_trans (by decide) (Nat.pow_le_pow_left hy 3)
    apply return_log_round (by decide) (by omega)
    exact Nat.le_trans (by decide)
      (Nat.mul_le_mul_left ((2-1)^8) (Nat.pow_le_pow_left (by omega : 4098≤z) 7))
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤l)
  rw [Nat.pow_add] at hv
  have hw : 25410*11^v≤z := by omega
  apply return_log_round (by decide) (by omega)
  rw [←Nat.add_assoc,Nat.pow_add,←Nat.mul_assoc]
  change 3^5*2^8*(3^(5*2))^5*(3^(5*2))^v≤1*z^7
  rw [Nat.one_mul]
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left hw 7)
  rw [Nat.mul_pow,←Nat.pow_mul 11,Nat.mul_comm v,Nat.pow_mul 11]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

end A211384Rounding
#print axioms A211384Rounding.return_log_even
