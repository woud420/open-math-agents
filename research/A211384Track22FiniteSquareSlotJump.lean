import A211384Track22FiniteSquareSlotBlock

/-!
# An interval bound from any small slot remainder

This works uniformly at every interior index, with the same
constant as for the endpoint given by the preceding quotient.
-/
namespace A211384Rounding
variable {p q z s : ℕ}

def BlockBound (p q z s : ℕ) :=
  ∀ i, q*(z-1)≤ i → i<q*z → Q p z*a (z-1)<(s+3)*Q p i

theorem block_bound (h : Crossing p q z)
    (ha : Q p z*a (q*z-1)<(s+3)*(Q q (z-1)*Q p (z-1))) : BlockBound p q z s := by
  intro i hl hr
  have hz := h.hz
  have ht := Nat.mul_lt_mul_of_pos_right ha (positive (by omega : 0<z-1))
  have hv := Nat.mul_le_mul_left (s+3) (h.interval_prior hl)
  have hu := Nat.mul_le_mul_left ((s+3)*Q p i) (term_mono (by omega : i≤q*z-1))
  rw [←quot q (z-1)] at hv
  apply Nat.lt_of_mul_lt_mul_right (a:=a (q*z-1))
  linarith

theorem Peak.remainder_block (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1) (hi : LowRemainder p q z s) :
    BlockBound p q z s ∨ BlockBound q p z s := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hh := (h.crossing (by omega)).ratio_slots hi
  rcases hs with hs|hs
  · exact .inr (block_bound (h.symm.crossing (by omega)) (h.remainder_left hz hs hf hb hh))
  refine .inl (block_bound (h.crossing (by omega)) (h.symm.remainder_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    hb (by unfold T G C L at *;rwa [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z))])))
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

theorem BlockBound.jump (hb : BlockBound p q z s) (h : Peak p q z) :
    a (z-1)*a (q*z-1)<(s+3)*a (q*z) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have ht := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hd := Nat.mul_lt_mul_of_pos_left (by omega : z-1<z) (by omega : 0<q)
  have hv := Nat.mul_lt_mul_of_pos_right (hb (q*z-1) (by omega : q*(z-1)≤q*z-1) (by omega))
    (positive (by have := lt_index hq (by omega : 0<z);omega : 0<q*z-1))
  rw [Nat.mul_assoc,Nat.mul_assoc,quot] at hv
  have hi := Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left p
    (Nat.sub_le (q*z) 1))))
  rw [←quot p (q*z),Nat.mul_left_comm (s+3)] at hi
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p z)
  exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))

theorem Peak.remainder_jump (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1) (hi : LowRemainder p q z s) :
    a (z-1)*a (p*z-1)<(s+3)*modulus (p*z) ∨
    a (z-1)*a (q*z-1)<(s+3)*modulus (q*z) := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [←h₁,←h₂]
  exact (h.remainder_block hz hs hf hb hi).symm.imp
    (fun he=>he.jump h.symm) (fun he=>he.jump h)

end A211384Rounding
#print axioms A211384Rounding.Peak.remainder_block
#print axioms A211384Rounding.Peak.remainder_jump
