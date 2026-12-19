import A211384Track22BendSide

/-!
# Large simultaneous jumps on every side after exchange
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.swap (h : Crossing p q z) : Crossing q p z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  refine ⟨hq,hp,hz,?_,?_⟩
  · apply (value_top (by omega) (by omega)).mpr
    rw [value_symm,Nat.mul_comm q]
    exact (value_top (by omega) (by omega)).mp h.drop
  apply Nat.le_of_not_lt
  intro he
  have ht := (value_top (by omega) (by omega)).mp he
  rw [value_symm,Nat.mul_comm q] at ht
  exact Nat.not_lt_of_le h.previous ((value_top (by omega) (by omega)).mpr ht)

theorem share_swap (hs : share p q z b) : share q p z b := by
  unfold share T G C L
  rw [Nat.gcd_comm,Nat.mul_comm q p,Nat.lcm_comm,
    Nat.add_comm,Nat.mul_comm (a (q*(z-1))) (burden p z b),
    Nat.mul_comm (burden q z b),Nat.mul_comm (a (q*(z-1))) (a (p*(z-1)))]
  exact hs

theorem Crossing.all_large (h : Crossing p q z) (hs : share p q z (a (z-1)+2))
    (hf : (test p q z).fits (proposal a z 1 z)) :
    27*a (z-1)<a z ∧ 4*a (p*z-1)<a (p*z) ∧ 4*a (q*z-1)<a (q*z) := by
  obtain ⟨hh,_,hp,hq⟩ := h.triple_reset hs hf
  exact ⟨hh,h.side_four hs hq (by omega),h.swap.side_four (share_swap hs) hp (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.swap
#print axioms A211384Rounding.share_swap
#print axioms A211384Rounding.Crossing.all_large
