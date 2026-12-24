import A211384Track22RecoverDownPower

/-!
# Counting only the decreases outside a selected set of indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def downScale (S : Finset ℕ) (p x i : ℕ) := 2^((downSet p x i) \ S).card

def downLevel (S : Finset ℕ) (p x i : ℕ) := downScale S p x i * Q p i

def downFee (S : Finset ℕ) (p x i : ℕ) :=
  min (Q p x) (downLevel S p x (i-1)) - min (Q p x) (downLevel S p x i)

theorem down_scale_step {S : Finset ℕ} (hx : x ≤ i) (p : ℕ) :
    downScale S p x (i+1) =
    if Q p (i+1)<Q p i ∧ i+1 ∉ S then 2*downScale S p x i else downScale S p x i := by
  unfold downScale
  split
  · rename_i hd
    have hs : downSet p x (i+1) \ S = insert (i+1) (downSet p x i \ S) := by
      ext j
      simp only [mem_sdiff,mem_insert,downSet_mem]
      by_cases he : j=i+1
      · subst j;rw [Nat.add_sub_cancel];simp only [le_refl,show x < i+1 by omega, Nat.not_succ_le_self];tauto
      simp only [he,false_or]
      exact ⟨fun ⟨⟨hl,hu,hg⟩,hh⟩ => ⟨⟨hl,by omega,hg⟩,hh⟩,
        fun ⟨⟨hl,hu,hg⟩,hh⟩ => ⟨⟨hl,by omega,hg⟩,hh⟩⟩
    rw [hs,card_insert_of_notMem (by simp [downSet_mem]),pow_succ']
  rename_i hd
  congr 2
  ext j
  simp only [mem_sdiff,downSet_mem]
  by_cases he : j=i+1
  · subst j;rw [Nat.add_sub_cancel];simp only [le_refl,show x < i+1 by omega, Nat.not_succ_le_self];tauto
  exact ⟨fun ⟨⟨hl,hu,hg⟩,hh⟩ => ⟨⟨hl,by omega,hg⟩,hh⟩,
    fun ⟨⟨hl,hu,hg⟩,hh⟩ => ⟨⟨hl,by omega,hg⟩,hh⟩⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.down_scale_step
