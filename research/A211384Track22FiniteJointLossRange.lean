import A211384Track22FiniteJointLossBlocks

/-!
# Restricting unrepeated primes to two distinct prime-power deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointBlockCell (p q z r s : Nat) :=
  jointCell p q z (jointBlock z r) (jointBlock z s)

theorem joint_block_cell_need (hp : 0<p) (hq : 0<q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) :
    jointBlockCell p q z r s∣requirement p q z :=
  corner_raw_need hp hq (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2)
    (joint_block_corner hr) (joint_block_corner hs)

theorem joint_block_cell_raw (hp : 0<p) (hq : 0<q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (h₁ : i∣z/jointBlock z r) (h₂ : j∣z/jointBlock z s) :
    cornerRaw p q z i j∣jointBlockCell p q z r s := by
  have h₃ := positive (Nat.mul_pos hp hi.1)
  have h₄ := positive (Nat.mul_pos hq hj.1)
  have h₅ := positive (Nat.mul_pos hp (joint_block_corner hr).1)
  have h₆ := positive (Nat.mul_pos hq (joint_block_corner hs).1)
  exact corner_restrict (Nat.mul_pos h₃ h₄) (Nat.mul_pos h₅ h₆)
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ h₁))
      (divides (Nat.mul_dvd_mul_left _ h₂))) (dvd_refl _)

theorem joint_block_cell_step (hp : 1<p) (hq : 0<q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) :
    jointBlockCell p q z r s∣Q p (z/jointBlock z r) := by
  have h₁ := hp
  have hp := Nat.zero_lt_of_lt hp
  have hi := joint_block_corner hr
  have hj := joint_block_corner hs
  have ha := positive (Nat.mul_pos hp hi.1)
  have hb := positive (Nat.mul_pos hq hj.1)
  have hz' := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2
  have h₀ := Nat.dvd_trans (divides (Nat.mul_dvd_mul_left q hj.2.2))
    (show a (q*z)∣modulus (p*q*z) from
      (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hq hz')
        (by rw [Nat.mul_assoc];exact lt_index (by omega) (Nat.mul_pos hq hz'))
        (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left ..))
  apply (residual_spec (Nat.mul_pos ha hb)).mpr
  rw [←Nat.mul_assoc,←quot p (z/jointBlock z r)]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (divides hi.2.2)) h₀

end A211384Rounding
#print axioms A211384Rounding.joint_block_cell_need
#print axioms A211384Rounding.joint_block_cell_raw
#print axioms A211384Rounding.joint_block_cell_step
