import A211384Track22RecoverRangeSharp

/-!
# Reversing the rounded growth bound from a fixed endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def backStep (n t u : ℕ) := (u-fee n (t+1))/modulus t*modulus t

def rewind (n t u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => backStep n (t-(k+1)) (rewind n t u k)

theorem backStep_bound (he : ¬Earlier n) (ht : 3 ≤ t) (hu : a (t+1) ≤ u) :
    a t ≤ backStep n t u ∧
    backStep n t u + fee n (t+1) + (u-fee n (t+1))%modulus t = u := by
  have hh := fee_bound he t
  have hl := Nat.mul_le_mul_right (modulus t)
    (Nat.div_le_div_right (c:=modulus t) (show a t ≤ u-fee n (t+1) by omega))
  rw [Nat.div_mul_cancel (modulus_dvd ht)] at hl
  have ha := Nat.mod_add_div (u-fee n (t+1)) (modulus t)
  rw [Nat.mul_comm (modulus t)] at ha
  exact ⟨hl,by unfold backStep;omega⟩

theorem rewind_upper (he : ¬ Earlier n) (ht : 3+k ≤ t) (hu : a t ≤ u) :
    a (t-k) ≤ rewind n t u k := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have hh := ih (by omega)
    rw [show t-k=t-(k+1)+1 by omega] at hh
    exact (backStep_bound he (by omega) hh).1

theorem rewind_mono (hu : u ≤ v) (n t k : ℕ) :
    rewind n t u k ≤ rewind n t v k := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.sub_le_sub_right ih _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.backStep_bound
#print axioms A211384Rounding.LastFall.rewind_upper
#print axioms A211384Rounding.LastFall.rewind_mono
