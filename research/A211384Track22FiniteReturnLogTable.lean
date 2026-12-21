import A211384Track22FiniteReturnLogWeight

/-!
# Explicit compensation at small least primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnLogTable (s k t : Nat) (T : Finset Nat) :=
  3^5*2^8*(3^(5*k))^T.card≤(s-1)^8*(s^7*(∏ r∈T, r)^7) ∧
  3^(5*k)≤t^7 ∧ (∀ r∈T, r^7≤3^(5*k)) ∧
  (∀ r∈Finset.range t, Nat.Prime r → s<r → r∈T)

theorem returnLogTable.budget {S T : Finset Nat}
    (h : returnLogTable s k t T) (hr : ∀ r∈S, Nat.Prime r ∧ s<r) :
    3^5*2^8*(3^(5*k))^S.card ≤ (s-1)^8*(s^7*(∏ r∈S, r)^7) := by
  refine return_log_budget h.2.2.1 ?_ h.1 (Nat.pow_pos (by decide))
  intro r hd hh
  obtain ⟨hp,hl⟩ := hr r hd
  have ht : t≤r := Nat.le_of_not_lt fun hi=>hh (h.2.2.2 r (Finset.mem_range.mpr hi) hp hl)
  exact Nat.le_trans h.2.1 (Nat.pow_le_pow_left ht _)

set_option maxHeartbeats 1000000 in
private theorem log_table :
    returnLogTable 3 2 5 ∅ ∧ returnLogTable 5 3 11 {7} ∧
    returnLogTable 11 4 24 {13,17,19,23} ∧
    returnLogTable 17 5 51 {19,23,29,31,37,41,43,47} ∧
    returnLogTable 41 6 111 {43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109} := by
  unfold returnLogTable
  decide +kernel

theorem return_log_table {S : Finset Nat} (hs : Nat.Prime s)
    (hl : 3≤s) (hu : s≤63) (hn : s≠37)
    (hr : ∀ r∈S, Nat.Prime r ∧ s<r) :
    3^5*2^8*(3^(5*(Nat.log 2 s+1)))^S.card≤(s-1)^8*(s^7*(∏ r∈S, r)^7) := by
  have aux {w k t : Nat} {T : Finset Nat} (h : returnLogTable w k t T)
      (hw : w≤s) (hk : s<2^k) :
      3^5*2^8*(3^(5*(Nat.log 2 s+1)))^S.card≤(s-1)^8*(s^7*(∏ r∈S, r)^7) := by
    have hh := h.budget (S:=S) (fun r ha=>⟨(hr r ha).1,Nat.lt_of_le_of_lt hw (hr r ha).2⟩)
    have hi := Nat.log_lt_of_lt_pow (by omega : s≠0) hk
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0<3) (Nat.mul_le_mul_left _ hi)) _))
      (Nat.le_trans hh (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _))))
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := log_table
  have hv : (s<4) ∨ (5≤s ∧ s<8) ∨ (11≤s ∧ s<16) ∨ (17≤s ∧ s<32) ∨ (41≤s ∧ s<64) := by
    interval_cases s <;> first | omega | contradiction
  rcases hv with h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact aux h₁ hl h
  · exact aux h₂ h h'
  · exact aux h₃ h h'
  · exact aux h₄ h h'
  · exact aux h₅ h h'

end A211384Rounding
#print axioms A211384Rounding.returnLogTable.budget
#print axioms A211384Rounding.return_log_table
