import A211384Track22FiniteSquareDilationPair

/-!
# Counting the excluded short rational approximations
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


noncomputable def misses (J M N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter (fun p=>Miss p J M)

theorem excluded_count (hJ : 1≤J) (hM : J^2≤M) (hN : N=M*W) (hk : 1≤W) :
    #(misses J M N)≤6*J^4*W := by
  classical
  have hc : 0<M := Nat.lt_of_lt_of_le (Nat.pow_pos hJ) hM
  have h₀ : ∀ p∈misses J M N, ∃ j d, j∈Icc 1 J ∧ d∈range (J*W+1) ∧
      j*p≤12*M*d+J^2 ∧ 12*M*d≤j*p+J^2 := by
    intro p hp
    obtain ⟨hp,j,d,hj,hd,he⟩ := mem_filter.mp hp
    have ha := Nat.mul_le_mul (mem_Icc.mp hj).2 (Nat.le_of_lt_succ (mem_range.mp hp))
    have hh : d≤J*W := by
      apply Nat.le_of_mul_le_mul_left _ hc
      have hv := Nat.le_mul_of_pos_right M (Nat.mul_pos hJ hk)
      rw [hN] at ha
      have : M*d=0 ∨ M≤M*d := by
        rcases d with _|d
        · left;simp
        right; exact Nat.le_mul_of_pos_right _ (by omega)
      rcases this with hi|hi <;> linarith
    exact ⟨j,d,hj,mem_range.mpr (by omega),hd,he⟩
  choose! f g h using h₀
  let S := Icc 1 J ×ˢ (range (J*W+1) ×ˢ range (2*J^2+1))
  have ht : #(misses J M N)≤#S := by
    apply card_le_card_of_injOn (fun p=>(f p,g p,f p*p+J^2-12*M*g p))
    · intro p hp
      obtain ⟨hi,hj,hd,he⟩ := h p hp
      exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,mem_range.mpr (by dsimp;omega)⟩⟩
    intro i hi j hj he
    obtain ⟨hi,_,_,hb⟩ := h i hi
    obtain ⟨_,_,_,hd⟩ := h j hj
    simp only [Prod.mk.injEq] at he
    obtain ⟨hf,hg,he⟩ := he
    rw [←hf,←hg] at he hd
    exact Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hi).1 (by omega)
  simp only [S,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hv := Nat.mul_pos hJ hk
  have hh := Nat.pow_pos hJ (n:=2)
  exact Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (show J*W+1≤2*(J*W) by omega) (show 2*J^2+1≤3*J^2 by omega)))
    (Nat.le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.excluded_count
