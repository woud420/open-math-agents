import A211384Track22FiniteSquareSlotDrop
import A211384Track22OriginEqual

/-!
# Large drops near the lower edge of every slot

A small relative slot remainder inflates one preceding quotient and
forces quadratic growth even when the slot count is small.
-/
namespace A211384Rounding
variable {p q z s : ℕ}

def LowRemainder (p q z s : ℕ) :=
  multiplier (p*q*z)*Q p z*(a (z-1)+2)≤slots p q z*Q p (q*z)*(a (z-1)+2+s)

theorem Peak.remainder_drop (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1) (hi : LowRemainder p q z s) :
    Q p z*a (z-1)<(s+3)*Q p (z-1) ∨ Q q z*a (z-1)<(s+3)*Q q (z-1) := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hh := (h.crossing (by omega)).ratio_slots hi
  rcases hs with hs|hs
  · exact .inr (h.slot_drop_left hz hs hf hb hh)
  refine .inl (h.symm.slot_drop_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    hb (by unfold T G C L at *;rwa [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z))]))
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

theorem Peak.remainder_cube (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1) (hi : LowRemainder p p z s) :
    a (z-1)^3<(s+3)^2*modulus z := by
  have ht := Or.elim (h.remainder_drop hz hs hf hb hi) id id
  rw [←(h.step_resets (by omega) (by omega) hs hf).1,Nat.pow_succ,Nat.pow_two,Nat.pow_two]
  exact (h.crossing (by omega)).two_falls ht ht

theorem Peak.remainder_square (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hi : LowRemainder p q z 1) :
    (a (z-1)+2)^2<modulus z := by
  have hw := step_base_size (by omega : 26≤z)
  have hh := h.remainder_cost hz hs hf (by omega : 1+3≤a (z-1)-1) hi
  have := Nat.mul_le_mul_right (4*modulus z) (Nat.le_of_lt h.loss)
  apply Nat.lt_of_mul_lt_mul_left (a:=4*Q p z)
  linarith

end A211384Rounding
#print axioms A211384Rounding.Peak.remainder_drop
#print axioms A211384Rounding.Peak.remainder_square
#print axioms A211384Rounding.Peak.remainder_cube
