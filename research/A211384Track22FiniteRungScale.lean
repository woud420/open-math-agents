import A211384Track22FiniteRungLower

/-!
# Scaling the interval cover by any positive integer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem ScaleWidth.scaled (hv : 0<v) (h : ScaleWidth p l (k+1)) (hu : 1<p)
    (hh : ∀ i∈l, 0< i ∧ p*(v*i)≤z) (hz : 1≤z) (hb : b≤z)
    (hs : ∀ i∈l, ∀ j∈l, i<j → b≤j) :
    (∏ i∈l,Q p (v*i))*a b^k≤a z^(k+1) := by
  let g : Nat ↪ Nat := ⟨(v*·),fun _ _ he=>Nat.mul_left_cancel hv he⟩
  have hw : ScaleWidth p (l.map g) (k+1) := by
    intro i hi
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    have hsub : ((l.map g).filter (fun j=>g i≤j ∧ j<p*g i)) ⊆
        (l.filter (fun j=>i≤j ∧ j<p*i)).map g := by
      intro j hj
      obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
      obtain ⟨j,hj₁,rfl⟩ := Finset.mem_map.mp hj'
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨hj₁,?_⟩,rfl⟩
      change v*i≤v*j ∧ v*j<p*(v*i) at hj''
      rw [Nat.mul_left_comm] at hj''
      exact ⟨Nat.le_of_mul_le_mul_left hj''.1 hv,Nat.lt_of_mul_lt_mul_left hj''.2⟩
    exact Nat.le_trans (Finset.card_le_card hsub) (by rw [Finset.card_map];exact h i hi')
  have ht : (∏ i∈l.map g,Q p i)*a b^k≤a z^(k+1) := by
    refine hw.roots hu ?_ hz hb ?_
    · intro i hi
      obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
      exact ⟨Nat.mul_pos hv (hh i hi').1,(hh i hi').2⟩
    intro i hi j hj
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hj
    change v*i<v*j → b≤v*j
    intro hij
    exact Nat.le_trans (hs _ hi' _ hj' (Nat.lt_of_mul_lt_mul_left hij)) (Nat.le_mul_of_pos_left _ hv)
  rw [Finset.prod_map] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.ScaleWidth.scaled
