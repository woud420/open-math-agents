import A211384Track22RecoverHalfSum

/-!
# Combining all charges on an interval without triple drops
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.lift_piece (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838*8838 ≤ u) (hv : v < n) (ht : v ≤ 3*u) (hl : u ≤ v)
    (hs : ∀ i ∈ otherFalls p u v, TwoPrimes i)
    (hb : ∀ i ∈ liftDown p u v, 32*(liftDown p u v).card ≤ Q 2 (i/2)) :
    Q p u ≤ 2*Q p v := by
  classical
  let S := downSet p u v
  let L := liftDown p u v
  have ha := down_cost (p:=p) (S:=S) hl (by simp [S])
  have he : downLevel S p u v = Q p v := by simp [downLevel,downScale,S]
  have hf : Ioc u v ∩ S = S := by
    apply inter_eq_right.mpr
    intro i hi
    have hh := downSet_mem.mp hi
    exact mem_Ioc.mpr ⟨hh.1,hh.2.1⟩
  rw [he,hf] at ha
  have hd : L ⊆ S := fun _ hi => (otherFalls_iff.mp (liftDown_iff.mp hi).1).1
  have hh := h.lift_sum hp (by omega : 8838 ≤ u) hv hd hb
  have hg := h.small_piece (S:=S) (T:=S \ L) sdiff_subset hp hu hv ht hl (by
    intro i hi
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hi
    obtain ⟨hx,hy,_⟩ := downSet_mem.mp hm
    refine ⟨hx,hy,?_⟩
    by_cases ht' : PurePower i
    · exact .inl ht'
    have ho := otherFalls_iff.mpr ⟨hm,ht'⟩
    obtain ⟨r,s,hr,hs',hr',hd'⟩ := hs i ho
    right
    refine ⟨s,hs',r,hr.one_lt,hr',hd',?_⟩
    by_contra! hh'
    exact hne (liftDown_iff.mpr ⟨ho,r,s,hr,hs',hr',hd',hh'⟩))
  have hm : (∑ i ∈ S \ L, downFee S p u i) + (∑ i ∈ liftDown p u v, downFee S p u i) =
      (∑ i ∈ S, downFee S p u i) := sum_sdiff hd
  rw [←hm] at ha
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.lift_piece
