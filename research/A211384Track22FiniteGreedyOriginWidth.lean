import A211384Track22FiniteGreedyOriginTerm

/-!
# Wide sets of incomparable greedy multipliers or a single very large factor on a small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginFamily.factor_large (h : OriginFamily p q z d k m l)
    (hp : 1<p) (hq : 0<q) (hz : 0<z) (he : l.card≤s) :
    ∃ i∈l,m*k^l.card<originTerm p z d i^s := by
  have hp' := Nat.zero_lt_of_lt hp
  have hl := fun i hi=>((prime_rows_iff hz).mp (h.rows (x:=i) hi)).1
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image l (originTerm p z d) h.nonempty
  have hu := Nat.pos_of_dvd_of_pos (rise_floor_dvd hp' hq hz hl) (corner_num_pos hz)
  have hv := Finset.prod_pos (f:=originTerm p z d) (s:=l)
    (fun j hj=>origin_term_pos hp' (hl j hj).1)
  have ht := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu) (lt_of_lt_of_le h.fails
    (Nat.le_of_dvd hv (origin_term_prod hp hq hz hl)))
  refine ⟨i,hi,lt_of_lt_of_le ht (le_trans ?_
    (Nat.pow_le_pow_right (origin_term_pos hp' (hl i hi).1) he))⟩
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' hmax

def OriginWide (p z b s : Nat) :=
  ∃ l : Finset Nat, s<l.card ∧
    (∀ u∈l, CornerIndex z u ∧ b<multiplier (p*u) ∧ ¬a (p*u)∣a z) ∧
    (∀ i∈l,∀ j∈l,i≠j → ¬i∣j)

theorem origin_wide_of_exclusive {f g : Nat→Nat}
    (hl : ∀ i∈l,OriginExclusive p q z d b i (f i) (g i) l)
    (he : ∀ i∈l,∀ j∈l,i≠j → ¬g i∣g j) (hp : 0<p) (hs : s<l.card) :
    OriginWide p z b s := by
  have hi : Set.InjOn g ↑l := by
    intro i hi j hj hg
    exact of_not_not fun hn=>he i hi j hj hn (by rw [hg])
  refine ⟨l.image g,by rwa [Finset.card_image_of_injOn hi],?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_,w,ha,_⟩ := hl i hi
    have hv := ha.2.2.2.2.2.2.1
    exact ⟨hv.1,lt_of_lt_of_le ha.2.2.1 (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos hp hv.1.1))
      hv.2.2.2.2.1),hv.2.1⟩
  intro u hu v hv hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  exact he i hi j hj (fun h=>hn (congrArg g h))

end A211384Rounding
#print axioms A211384Rounding.OriginFamily.factor_large
#print axioms A211384Rounding.origin_wide_of_exclusive
