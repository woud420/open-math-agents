import A211384Track22RecoverNarrowCross

/-!
# Multiplying the growth captured by either of two scaled intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def DoubleFall (i : ℕ) := Q 2 i < Q 2 (i-1) ∧ Q 3 i < Q 3 (i-1)

def pairValue (i : ℕ) := a (2*i)*a (3*i)

theorem raised_product
    (hh : Q p (i-1) ≤ Q p i) (r : ℕ) :
    a (p*(i-1))*a (r*(i-1))*a i ≤ a (p*i)*a (r*i)*a (i-1) := by
  have hv := Nat.mul_le_mul hh (term_mono (Nat.mul_le_mul_left r (Nat.sub_le i 1)))
  have ht := Nat.mul_le_mul_right (a i*a (i-1)) hv
  rw [←quot p (i-1),←quot p i]
  convert ht using 1 <;> ac_rfl

theorem pair_capture (hh : ¬DoubleFall i) :
    pairValue (i-1)*a i ≤ pairValue i*a (i-1) := by
  by_cases h : Q 2 (i-1) ≤ Q 2 i
  · exact raised_product h 3
  have hv : Q 3 (i-1) ≤ Q 3 i :=
    Nat.le_of_not_lt (fun he => hh ⟨by omega,he⟩)
  unfold pairValue
  rw [Nat.mul_comm (a (2*(i-1))),Nat.mul_comm (a (2*i))]
  exact raised_product hv 2

theorem pairValue_mono (h : i ≤ j) : pairValue i ≤ pairValue j :=
  Nat.mul_le_mul (term_mono (Nat.mul_le_mul_left _ h)) (term_mono (Nat.mul_le_mul_left _ h))

theorem pairValue_pos (hi : 0 < i) : 0 < pairValue i :=
  Nat.mul_pos (positive (by omega)) (positive (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.raised_product

#print axioms A211384Rounding.LastFall.pair_capture
#print axioms A211384Rounding.LastFall.pairValue_mono
#print axioms A211384Rounding.LastFall.pairValue_pos
