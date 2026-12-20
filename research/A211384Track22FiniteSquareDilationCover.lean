import A211384Track22FiniteSquareDilationQuot

/-!
# Covering the primes by the four sets of exceptional inputs
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem dilation_cover (hm : 0<M) (hj : 37≤J) (hb : J*B=12*M)
    (hd : 36*N≤J*d) (hd' : d≤N)
    (hw : 2*N≤W) (hk : 2*M*N≤W) (hc : BinaryCap r W)
    (hh : 2^m*(2*N)≤W) (ht : 2*M≤2^(m+1)) :
    N.primesLE⊆range 3 ∪ misses J M N ∪ bandHeavy N W d 1 ∪
      scaledUnion N W M (r^(m+1)) ∪ ratioUnion N W M (r^(m+1)) := by
  classical
  intro p hp
  obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
  simp only [mem_union,mem_range]
  by_cases hu : p<3
  · exact .inl (.inl (.inl (.inl hu)))
  by_cases he : Miss p J M
  · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩))))
  have hv : 0<B := Nat.pos_of_mul_pos_left (by omega : 0<J*B)
  obtain ⟨k,t,h₁,h₂,h₃,h₄,h₅⟩ := short_covered hp'.pos (by omega) hb hv he
  obtain ⟨hi,hj',hl⟩ := match_index hm hj hp h₂ hd h₃ h₄ h₅
  have ha := dyadic_bound hc (by omega : 1<p)
    (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : p≤2*N)) hh) (by omega : k≤2^(m+1))
  have hb' := dyadic_bound hc (by omega : 1<t)
    (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : t≤2*N)) hh) (by omega : M≤2^(m+1))
  rcases dilated_prime hp' (by omega) (by omega) hm ha hb' h₃ h₄ h₅ with he'|he'|he'
  · refine .inl (.inl (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hp⟩,?_,by omega⟩)))
    simpa only [Nat.pow_one] using (Nat.le_trans he' (term_mono hl))
  · have h₉ := Nat.le_trans (Nat.mul_le_mul hi.le hp) hk
    exact .inl (.inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr (by omega),mem_filter.mpr
      ⟨mem_Icc.mpr (by omega),he',h₉⟩⟩))
  exact .inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr (by omega),mem_filter.mpr
    ⟨mem_Icc.mpr (by omega),by rw [←hj'];exact he',by omega⟩⟩)

theorem dilation_total (hm : J^2≤M) (hj : 37≤J) (hb : J*B=12*M)
    (hd : 36*N≤J*d) (hd' : d≤N) (hn : N=M*D) (hv : 1≤D)
    (hw : 2*N≤W) (hk : 2*M*N≤W) (hc : BinaryCap r W)
    (hh : 2^m*(2*N)≤W) (ht : 2*M≤2^(m+1)) :
    #N.primesLE≤3+6*J^4*D+(d+4*M*r^(m+1))*(Nat.log 2 (a W)+1) := by
  have h₁ : 0<M := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0<J)) hm
  have h₂ := card_le_card (dilation_cover h₁ hj hb hd hd' hw hk hc hh ht)
  have h₃ := Nat.le_mul_of_pos_right M hv
  have h₄ := band_count (R:=1) (N:=N) (W:=W) (Nat.pos_of_mul_pos_left (by omega : 0<J*d))
  have h₅ := scaled_union_count (N:=N) (W:=W) (M:=M) (R:=r^(m+1))
  have h₆ := ratio_union_count (N:=N) (W:=W) (R:=r^(m+1)) h₁
  have h₇ := excluded_count (by omega : 1≤J) hm hn hv
  have h₈ := Nat.le_trans h₂ (card_union_le ..)
  have h₉ := Nat.le_trans h₈ (Nat.add_le_add_right (card_union_le ..) _)
  have h₁₀ := Nat.le_trans h₉ (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _)
  have h₁₁ := Nat.le_trans h₁₀ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _) _)
  rw [card_range] at h₁₁
  linarith only [h₁₁,h₄,h₅,h₆,h₇]

end A211384Rounding
#print axioms A211384Rounding.dilation_cover
#print axioms A211384Rounding.dilation_total
