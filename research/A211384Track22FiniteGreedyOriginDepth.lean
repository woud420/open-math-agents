import A211384Track22FiniteGreedyOriginDeep

/-!
# Bound the count of shallow increments by width times logarithmic height
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originHeight (p s : Nat) := 8*s*((2*p+1).log2+1)

theorem origin_radius (p s : Nat) : originRadius p s≤2^originHeight p s := by
  apply le_trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=2*p+1))) (4*s)) 2)
  rw [←Nat.pow_mul,←Nat.pow_mul,originHeight]
  have he : ((2*p+1).log2+1)*(4*s*2)=8*s*((2*p+1).log2+1) := by ring
  rw [he]

theorem origin_drop (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : i∣j)
    (he : i≠j) : (z/j).log2<(z/i).log2 := by
  have hi' := hi.complement
  have hj' := hj.complement
  have hv := Nat.lt_of_le_of_ne (Nat.le_of_dvd hj.1 hd) he
  have hl := Nat.mul_lt_mul_of_pos_left hv (Nat.zero_lt_of_lt hj'.1)
  have hl := lt_of_lt_of_eq hl (hj'.2.2.trans hi'.2.2.symm)
  refine tie_log_drop (Nat.zero_lt_of_lt hj'.1) (Nat.lt_of_mul_lt_mul_right hl) ?_
  apply Nat.dvd_of_mul_dvd_mul_right hi.1
  rw [hi'.2.2]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hd) (by rw [hj'.2.2])

theorem OriginThin.near (h : OriginThin p z d b s) (hz : 0<z) (hk : k≤2^n) :
    (originClose p z d b k).card≤n*s := by
  let l := originClose p z d b k
  let f := fun r=> l.filter (fun i=>(z/i).log2=r)
  have hl : l⊆(Finset.range n).biUnion f := by
    intro i hi
    have hi' := origin_close_row hz hi
    have hv := (Finset.mem_filter.mp hi).2.2
    have hh := lt_of_lt_of_le hv (Nat.mul_le_mul_right i hk)
    have he : (z/i).log2<n := by
      by_contra! he
      have hp := (Nat.le_log2 (Nat.zero_lt_of_lt hi'.complement.1).ne').mp he
      apply Nat.not_lt_of_ge _ hh
      exact le_trans (Nat.mul_le_mul_right _ hp) hi'.complement.2.2.le
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr he,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  apply le_trans (Finset.card_le_card hl)
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ s _) (by rw [Finset.card_range])
  intro r _
  apply h
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
  intro i hi j hj he hd
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  have hv := origin_drop (origin_close_row hz hi) (origin_close_row hz hj) hd he
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_radius
#print axioms A211384Rounding.origin_drop
#print axioms A211384Rounding.OriginThin.near
