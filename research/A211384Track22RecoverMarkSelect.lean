import A211384Track22RecoverMarkCharge

/-!
# Retaining almost all primes when two doubling edges and a half step are used
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def markT (p : ℕ) := (2*p+1)/3
def markS (p : ℕ) := (4*p-1)/3

def markClear (p : ℕ) :=
  Q 4 p ≤ Q 4 (p-1) ∧ Q 2 (markT p) ≤ Q 2 (markT p-1)

theorem mark_many {S : Finset ℕ}
    (hs : ∀ i ∈ S, 25 ≤ i ∧ i%9=7 ∧ 4*i ≤ w ∧
      Q 2 i ≤ r ∧ Q 2 (2*i) ≤ r ∧ Q 2 (markT i) ≤ r) :
    ∃ T ⊆ S, #S ≤ #T+3*markExp w r ∧ ∀ i ∈ T, markClear i := by
  classical
  let A := S.filter fun i => Q 2 (i-1)<Q 2 i
  let B := S.filter fun i => Q 2 (2*(i-1))<Q 2 (2*i)
  let C := S.filter fun i => Q 2 (markT i-1)<Q 2 (markT i)
  have ha : #A ≤ markExp w r := by
    apply mark_rises (f:=fun i => i-1) (g:=fun i => i) (by decide)
    · intro i hi
      obtain ⟨hp,_,he,hh,_⟩ := hs i hi
      exact ⟨by omega,by omega,by omega,hh⟩
    intro i hi j hj h
    omega
  have hb : #B ≤ markExp w r := by
    apply mark_rises (f:=fun i => 2*(i-1)) (g:=fun i => 2*i) (by decide)
    · intro i hi
      obtain ⟨hp,_,he,_,hh,_⟩ := hs i hi
      exact ⟨by omega,by omega,by omega,hh⟩
    intro i hi j hj h
    omega
  have hc : #C ≤ markExp w r := by
    apply mark_rises (f:=fun i => markT i-1) (g:=markT) (by decide)
    · intro i hi
      obtain ⟨hp,_,he,_,_,hh⟩ := hs i hi
      exact ⟨by unfold markT;omega,by unfold markT;omega,by unfold markT;omega,hh⟩
    intro i hi j hj h
    have := (hs i hi).2.1
    have := (hs j hj).2.1
    unfold markT
    omega
  let T := S.filter markClear
  have ht : S ⊆ T ∪ (A ∪ B ∪ C) := by
    intro i hi
    by_cases h : markClear i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    apply mem_union_right
    unfold markClear at h
    push Not at h
    by_cases hu : Q 4 i ≤ Q 4 (i-1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h hu⟩)
    apply mem_union_left
    rcases mark_four (by have := (hs i hi).1;omega) (lt_of_not_ge hu) with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
  have := (card_le_card ht).trans (card_union_le ..)
  have := card_union_le (A ∪ B) C
  have := card_union_le A B
  exact ⟨T,filter_subset ..,by omega,fun i hi => (mem_filter.mp hi).2⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_many
