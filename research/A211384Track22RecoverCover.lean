import A211384Track22RecoverGap

/-!
# Growth cost of uncovered portions of a family of disjoint intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

set_option maxHeartbeats 650000 in
theorem gap_extend (h : Prior n) (hp : 1 < p) (hx : 0 < x) (hy : p*x ≤ y) (hn : y < n)
    (hu : (x+1470)^16*u ≤ c^16*a x) :
    (y+1470)^16*(Q p x*u) ≤ (3*p*c)^16*a y := by
  have hh := gap_estimate h (Nat.mul_pos (by omega : 0 < p) hx) hy hn
  have ht := Nat.le_mul_of_pos_left 1470 (by omega : 0 < p)
  have hs : 3*(p*x+1470) ≤ 3*p*(x+1470) := by
    rw [Nat.mul_assoc 3 p, Nat.mul_add p x 1470]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _)
  have he := Nat.mul_le_mul_right (a y) (Nat.pow_le_pow_left hs 16)
  rw [Nat.mul_pow (3*p) (x+1470)] at he
  have hg := Nat.mul_le_mul_left (Q p x) hu
  rw [Nat.mul_left_comm (Q p x) _ u,Nat.mul_left_comm (Q p x) _ (a x),quot] at hg
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (x+1470)^16 by positivity)
  rw [Nat.mul_left_comm,Nat.mul_pow (3*p) c]
  refine (Nat.mul_le_mul_left _ hg).trans ?_
  rw [Nat.mul_left_comm ((y+1470)^16)]
  refine (Nat.mul_le_mul_left _ (hh.trans he)).trans ?_
  exact le_of_eq (by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (c^16),Nat.mul_left_comm (c^16) ((x+1470)^16),
      Nat.mul_left_comm ((3*p)^16) ((x+1470)^16)])

theorem gap_chain (h : Prior n) {s : Finset ℕ} (hp : 1 < p) (hb : 0 < b)
    (hh : ∀ i∈s, b ≤ i ∧ p*i ≤ z) (ho : ∀ i∈s, ∀ j∈s, i < j → p*i ≤ j)
    (hz : b ≤ z) (hn : z < n) :
    (z+1470)^16*((∏ i∈s, Q p i)*a b) ≤ (3*(b+1470)*(3*p)^s.card)^16*a z := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    by_cases hl : s.Nonempty
    · let m := s.max' hl
      have hm : m∈s := s.max'_mem _
      obtain ⟨h₁,h₂⟩ := hh m hm
      have h₃ : ∀ i∈s.erase m,b ≤ i ∧ p*i ≤ m := by
        intro i hi
        obtain ⟨h₄,h₅⟩ := Finset.mem_erase.mp hi
        have h₆ : i≤m := Finset.le_max' s _ h₅
        exact ⟨(hh _ h₅).1,ho _ h₅ _ hm (by omega)⟩
      have hs := Finset.erase_subset m s
      have ht := lt_index hp (by omega : 0 < m)
      have h₄ := ih (s.erase m) (Finset.erase_ssubset hm) h₃
        (fun _ hi _ hj => ho _ (hs hi) _ (hs hj)) h₁ (by omega)
      rw [←Finset.mul_prod_erase _ _ hm,Nat.mul_assoc (Q p m),
        ←Finset.card_erase_add_one hm,@Nat.pow_succ' (3*p),←Nat.mul_assoc (3*(b+1470)),
        Nat.mul_comm (3*(b+1470)) (3*p),Nat.mul_assoc (3*p)]
      exact gap_extend h hp (by omega) h₂ hn h₄
    rw [Finset.not_nonempty_iff_eq_empty.mp hl,prod_empty,card_empty,
      Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact gap_estimate h hb hz hn

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gap_extend
#print axioms A211384Rounding.LastFall.gap_chain
