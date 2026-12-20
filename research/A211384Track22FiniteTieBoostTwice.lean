import A211384Track22FiniteTieBoostDisjoint

/-!
# Simultaneous budget for all proper odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_twice (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hz : 4∣z) :
    Q 2 q^(2*(tieBlocks z).card) ≤ (Q 2 z-1)^(2*(tieBlocks z).card)*Q z q := by
  let S := tieBlocks z
  have hb := h.base
  have hl : ∀ i∈S, 4≤ i ∧ 2*i+2≤z ∧ 4∣i := by
    intro i hi
    obtain ⟨_,_,_,_⟩ := tie_blocks hi hz
    omega
  let F := fun i=>a (q*(i-1))*a (q*(2*i))
  let G := fun i=>a (q*i)*a (q*(2*i+2))
  have hv := tie_double_disjoint (q:=q) S hl (by omega)
  have ht : (∏ i∈S, Q 2 q^2*F i) ≤ (∏ i∈S, (Q 2 z-1)^2*G i) :=
    Finset.prod_le_prod' fun i hi=>h.tie_charge_pair hw hq hi hz
  rw [Finset.prod_mul_distrib (f:=fun _=>Q 2 q^2) (g:=F), Finset.prod_mul_distrib (f:=fun _=>(Q 2 z-1)^2) (g:=G),Finset.prod_const,Finset.prod_const,
    ←Nat.pow_mul,←Nat.pow_mul] at ht
  have hp : 0<∏ i∈S, F i := by
    apply Finset.prod_pos
    intro i hi
    have := hl i hi
    exact Nat.mul_pos (positive (Nat.mul_pos (by omega) (by omega)))
      (positive (Nat.mul_pos (by omega) (by omega)))
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  refine Nat.le_trans (Nat.mul_le_mul_right _ ht) ?_
  rw [Nat.mul_assoc, Nat.mul_assoc _ (Q z q),Nat.mul_comm (Q z q),
    Nat.mul_assoc _ _ (a q), Nat.mul_assoc (∏ i∈S,F i),quot,Nat.mul_comm z]
  exact Nat.mul_le_mul_left _ hv

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_twice
