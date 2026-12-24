import A211384Track22RecoverDownChoice

/-!
# Splitting a quotient interval at the last exceptional decrease
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem piece_bound (hc' : 0 < c) (hu : u ≤ v) {S : Finset ℕ}
    (h₁ : ∀ i ∈ S, u < i ∧ i ≤ v ∧ Q p (i-1) ≤ c*Q p i)
    (h₂ : ∀ i j, u ≤ i → i ≤ j → j ≤ v → (∀ t ∈ S, t ≤ i ∨ j < t) →
      Q p i ≤ 2*Q p j) (hk : S.card ≤ k) :
    Q p u ≤ (2*c)^k*(2*Q p v) := by
  induction k generalizing v S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [pow_zero,Nat.one_mul]
    exact h₂ u v le_rfl hu le_rfl (by simp [he])
  | succ k ih =>
    by_cases he : S.Nonempty
    · let i := S.max' he
      have hi : i ∈ S := max'_mem S he
      obtain ⟨hl,ht,hg⟩ := h₁ i hi
      have hf := h₂ i v hl.le ht le_rfl (fun t hh => .inl (le_max' S t hh))
      have hh : (S.erase i).card ≤ k := by rw [card_erase_of_mem hi];omega
      have hb := ih (by omega : u ≤ i-1) (S:=S.erase i) (by
        intro t h
        obtain ⟨hn,hm⟩ := mem_erase.mp h
        have hx : t ≤ i := le_max' S t hm
        exact ⟨(h₁ t hm).1,by omega,(h₁ t hm).2.2⟩) (by
        intro r s hr hs hx hc
        apply h₂ r s hr hs (by omega)
        intro t hm
        by_cases hd : t=i
        · right;omega
        exact hc t (mem_erase.mpr ⟨hd,hm⟩)) hh
      rw [pow_succ,Nat.mul_assoc]
      apply hb.trans
      apply Nat.mul_le_mul_left
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hg.trans (Nat.mul_le_mul_left _ hf))
    have h₀ := h₂ u v le_rfl hu le_rfl (fun t hh => False.elim (he ⟨t,hh⟩))
    exact h₀.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.piece_bound
