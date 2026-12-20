import A211384Track22FiniteTieBoostDouble

/-!
# Two disjoint growth intervals per strict projection when four divides the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_charge_pair (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hi : i∈tieBlocks z) (hz : 4∣z) :
    Q 2 q^2*(a (q*(i-1))*a (q*(2*i))) ≤
      (Q 2 z-1)^2*(a (q*i)*a (q*(2*i+2))) := by
  obtain ⟨hl,ho,hu,r,he,hr,ho'⟩ := tie_blocks hi hz
  have hv := h.tie_scale hw hq hr ho' he
  have ha := h.before.tie_charge h.pair.right.large hl (by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    h.pair.right.large (.inr ⟨rfl,by omega⟩)
  have hb := h.before.tie_charge_right h.pair.right.large (i:=i) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega))
    (by omega)
  rw [Nat.mul_left_comm q 2]
  have hc := Nat.mul_le_mul (Nat.le_of_lt ha) hb
  rw [Nat.mul_mul_mul_comm (Q 2 q),Nat.mul_mul_mul_comm (Q 2 (q*i)),
    ←Nat.pow_two,←Nat.pow_two] at hc
  exact Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

theorem tie_blocks_separate (hi : i∈tieBlocks z) (hj : j∈tieBlocks z) (hz : 4∣z) :
    2*i+2≤j-1 ∨ j≤2*i := by
  obtain ⟨_,ho,_,r,hi,_,hr⟩ := tie_blocks hi hz
  obtain ⟨_,hp,_,t,hj,_,ht⟩ := tie_blocks hj hz
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_charge_pair
#print axioms A211384Rounding.tie_blocks_separate
