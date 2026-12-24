import A211384Track22RecoverTriResidue

/-!
# Counting downward steps with a multiplicative bound on each
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def downSet (p x y : ℕ) : Finset ℕ := (Ioc x y).filter fun i => Q p i < Q p (i-1)

theorem downSet_mem : i ∈ downSet p x y ↔ x < i ∧ i ≤ y ∧ Q p i < Q p (i-1) := by
  simp only [downSet,mem_filter,mem_Ioc,and_assoc]

theorem down_prev (hi : 2 ≤ i) (hb : b*a i ≤ c*a (i-1)) :
    b*Q p (i-1) ≤ c*Q p i := by
  have hh := term_mono (Nat.mul_le_mul_left p (Nat.sub_le i 1))
  rw [←quot p (i-1),←quot p i] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < i-1 by omega))
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply (Nat.mul_le_mul_left b hh).trans
  rw [Nat.mul_left_comm, Nat.mul_left_comm c]
  exact Nat.mul_le_mul_left _ hb

theorem down_count (hx : x ≤ y)
    (hb : ∀ i ∈ downSet p x y, b*Q p (i-1) ≤ c*Q p i) :
    b^(downSet p x y).card*Q p x ≤ c^(downSet p x y).card*Q p y := by
  induction y,hx using Nat.le_induction with
  | base => simp [downSet]
  | succ y hy ih =>
    have hh := ih (fun i hi => hb i (by
      rw [downSet_mem] at hi ⊢
      exact ⟨hi.1,by omega,hi.2.2⟩))
    by_cases hd : Q p (y+1) < Q p y
    · have hs : downSet p x (y+1) = insert (y+1) (downSet p x y) := by
        ext i
        rw [mem_insert,downSet_mem,downSet_mem]
        by_cases he : i=y+1
        · subst i;rw [Nat.add_sub_cancel];omega
        omega
      have ht := hb (y+1) (by rw [hs];exact mem_insert_self ..)
      rw [Nat.add_sub_cancel] at ht
      rw [hs,card_insert_of_notMem (by rw [downSet_mem];omega),pow_succ',pow_succ,
        Nat.mul_assoc,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left b hh).trans (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ ht)
    have hs : downSet p x (y+1) = downSet p x y := by
      ext i
      rw [downSet_mem,downSet_mem]
      by_cases he : i=y+1
      · subst i;rw [Nat.add_sub_cancel];omega
      omega
    rw [hs]
    exact hh.trans (Nat.mul_le_mul_left _ (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.downSet_mem
#print axioms A211384Rounding.LastFall.down_prev
#print axioms A211384Rounding.LastFall.down_count
