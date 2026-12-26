import A211384Track22RecoverChainRoot

/-!
# An exact geometric bound for all exceptional halving chains
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def chainAt (s j : ℕ) := (s-1)/2^j+1

theorem chainAt_range (hs : 0 < s) (j : ℕ) :
    (chainAt s j-1)*2^j < s ∧ s ≤ chainAt s j*2^j := by
  have ht := Nat.div_mul_le_self (s-1) (2^j)
  have hl := Nat.lt_div_mul_add (a:=s-1) (Nat.two_pow_pos j)
  unfold chainAt
  rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
  omega

theorem chainAt_half (s j : ℕ) :
    2*chainAt s (j+1)-1 ≤ chainAt s j ∧ chainAt s j ≤ 2*chainAt s (j+1) := by
  unfold chainAt
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
  generalize (s-1)/2^j = x
  omega

theorem chainAt_down (s : ℕ) (hj : i ≤ j) : chainAt s j ≤ chainAt s i :=
  Nat.add_le_add_right (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide) hj) (Nat.two_pow_pos i)) _

def chainMiss (z k : ℕ) : Finset ℕ :=
  (range (k+1)).biUnion fun j =>
    (rootMiss z).biUnion fun t => Ioc ((t-1)*2^j) (t*2^j)

theorem chainMiss_count (z k : ℕ) :
    #(chainMiss z k) ≤ #(rootMiss z)*(2^(k+1)-1) := by
  have hk : ∑ j ∈ range (k+1), 2^j = (2:ℕ)^(k+1)-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.pow_succ _ (k+1)]
      have := Nat.two_pow_pos (k+1)
      omega
  rw [←hk,mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le.trans ?_)
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t ht
  rw [Nat.card_Ioc,Nat.sub_mul,one_mul]
  generalize t*2^j = x
  generalize (2:ℕ)^j = y
  omega

theorem chain_clear (hs : 0 < s) (hm : s ∉ chainMiss z k)
    (hj : j ≤ k) (hl : 2 < chainAt s j) (hu : 4*chainAt s j ≤ z) :
    Q 2 (chainAt s j) ≤ Q 2 (chainAt s j-1) := by
  by_contra! hh
  have ht : chainAt s j ∈ rootMiss z := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hh⟩
  exact hm (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨_,ht,mem_Ioc.mpr (chainAt_range hs j)⟩⟩)

theorem chain_prune (z k : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, #S ≤ #T+#(rootMiss z)*(2^(k+1)-1) ∧
      ∀ p ∈ T, markS p ∉ chainMiss z k := by
  let T := S.filter fun p => markS p ∉ chainMiss z k
  have hu : #(S \ T) ≤ #(chainMiss z k) := by
    apply card_le_card_of_injOn markS
    · intro i hi
      obtain ⟨hh,he⟩ := mem_sdiff.mp hi
      exact by_contra fun hm => he (mem_filter.mpr ⟨hh,hm⟩)
    intro i _ j _ he
    unfold markS at he
    omega
  have hl : T ⊆ S := filter_subset _ _
  have he := card_sdiff_add_card_eq_card hl
  exact ⟨T,hl,by have := hu.trans (chainMiss_count z k);omega,
    fun _ hp => (mem_filter.mp hp).2⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.chainAt_range
#print axioms A211384Rounding.LastFall.chainAt_half
#print axioms A211384Rounding.LastFall.chainAt_down
#print axioms A211384Rounding.LastFall.chainMiss_count
#print axioms A211384Rounding.LastFall.chain_clear
#print axioms A211384Rounding.LastFall.chain_prune
