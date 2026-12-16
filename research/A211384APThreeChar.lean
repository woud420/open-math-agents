import A211384APUpper

/-!
# The real character modulo three and its partial sums
-/
noncomputable section
namespace A211384AP.Three
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

def part (n : ℕ) : ℕ := if n%3=1 then 1 else 0

def value (n : ℕ) : ℝ := if n%3=1 then 1 else if n%3=2 then -1 else 0

def twist : Twist where
  value := value
  part := part
  zero := by decide
  small := by intro i;unfold part;split <;> decide
  step := by
    intro i
    unfold part value
    have h := Nat.mod_lt i (by decide : 0 < 3)
    rw [Nat.add_mod]
    interval_cases i%3 <;> norm_num
  mul := by
    intro i j
    unfold value
    rw [Nat.mul_mod]
    have hi := Nat.mod_lt i (by decide : 0 < 3)
    have hj := Nat.mod_lt j (by decide : 0 < 3)
    interval_cases i%3 <;> interval_cases j%3 <;> norm_num

theorem norm_value (i : ℕ) : |twist.value i|≤1 := by
  change |value i|≤1
  unfold value
  split_ifs <;> norm_num

theorem prime_residue {i : ℕ} (hi : 4 ≤ i) (hp : i.Prime) (hv : twist.value i≠1) :
    i%3=2 := by
  have h₁ : ¬3∣i := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₂ : i%3≠1 := by
    intro he
    exact hv (if_pos he)
  omega

end A211384AP.Three
#print axioms A211384AP.Three.norm_value
#print axioms A211384AP.Three.prime_residue
