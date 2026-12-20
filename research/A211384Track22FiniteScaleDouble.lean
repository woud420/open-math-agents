import A211384Track22FiniteScaleCost
import A211384Track22FiniteSpanWindowFiveVirtual
import A211384Track22FiniteLaneEighth

/-!
# Bounding the same intervals after doubling both endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem ScaleWidth.doubled (h : ScaleWidth p l (k+1)) (hu : 1<p)
    (hh : ∀ i∈l, 0< i ∧ p*(2*i)≤z) (hz : 1≤z) (hb : b≤z)
    (hs : ∀ i∈l, ∀ j∈l, i<j → b≤j) :
    (∏ i∈l,Q p (2*i))*a b^k≤a z^(k+1) := by
  let g : Nat ↪ Nat := ⟨(2*·),fun _ _ he=>Nat.mul_left_cancel (by decide : 0<2) he⟩
  have hw : ScaleWidth p (l.map g) (k+1) := by
    intro i hi
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    have hsub : ((l.map g).filter (fun j=>g i≤j ∧ j<p*g i)) ⊆
        (l.filter (fun j=>i≤j ∧ j<p*i)).map g := by
      intro j hj
      obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
      obtain ⟨j,hj₁,rfl⟩ := Finset.mem_map.mp hj'
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨hj₁,?_⟩,rfl⟩
      change 2*i≤2*j ∧ 2*j<p*(2*i) at hj''
      rw [Nat.mul_left_comm] at hj''
      omega
    exact Nat.le_trans (Finset.card_le_card hsub) (by rw [Finset.card_map];exact h i hi')
  have ht : (∏ i∈l.map g,Q p i)*a b^k≤a z^(k+1) := by
    refine hw.roots hu ?_ hz hb ?_
    · intro i hi
      obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
      exact ⟨by change 0<2*i;have := hh i hi';omega,(hh i hi').2⟩
    intro i hi j hj
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hj
    change 2*i<2*j → b≤2*j
    intro hij
    have := hs _ hi' _ hj' (by omega)
    omega
  rw [Finset.prod_map] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.ScaleWidth.doubled
