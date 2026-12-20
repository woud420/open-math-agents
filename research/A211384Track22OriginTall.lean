import A211384Track22OriginBlock

/-!
# One of the two side moduli must dominate its predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.block_either (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    BlockFall p q z ∨ BlockFall q p z := by
  have hy := step_base_size (by omega : 26≤z)
  have hi := h.area_short hz hs hf hh
  exact (h.drop_high hz hs hf hh).imp
    (hi.fall (h.crossing (by omega)) (by omega))
    (hi.symm.fall (h.symm.crossing (by omega)) (by omega))

theorem BlockFall.jump (hf : BlockFall p q z) (h : Peak p q z) :
    a (z-1)*a (q*z-1)<7*a (q*z) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have ht := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hd := Nat.mul_lt_mul_of_pos_left (by omega : z-1<z) (by omega : 0<q)
  have hv := Nat.mul_lt_mul_of_pos_right (hf (q*z-1) (by omega : q*(z-1)≤q*z-1) (by omega))
    (positive (by have := lt_index hq (by omega : 0<z);omega : 0<q*z-1))
  rw [Nat.mul_assoc,Nat.mul_assoc,quot] at hv
  have hi := Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left p
    (Nat.sub_le (q*z) 1))))
  rw [←quot p (q*z),Nat.mul_left_comm 7] at hi
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p z)
  exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))

def TallJump (q z : Nat) :=
  a (z-1)*a (q*z-1)<7*modulus (q*z)

theorem Peak.tall_either (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    TallJump p z ∨ TallJump q z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  unfold TallJump
  rw [←h₁,←h₂]
  exact (h.block_either hz hs hf hh).symm.imp
    (fun he=>he.jump h.symm) (fun he=>he.jump h)

end A211384Rounding
#print axioms A211384Rounding.Peak.block_either
#print axioms A211384Rounding.BlockFall.jump
#print axioms A211384Rounding.Peak.tall_either
