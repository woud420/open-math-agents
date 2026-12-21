import A211384Track22FiniteReturnSlopePrime

/-!
# A lower bound on each intervening composite modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Any excess over rounding up to the pitch needs the odd-index jump to
cover the denominator change plus the entire minimal rounding cost. -/
theorem return_step_excess (hi : 2≤ i) (hh : Q 2 i+returnRound i<Q 2 (i+1)) :
    ¬IsPrime (2*i+1) ∧
    (Q 2 i+returnRound i)*a (i+1)≤a (2*i+1) ∧
    Q 2 i*(a (i+1)-a i)+returnRound i*a (i+1)≤modulus (2*i+1) := by
  have ht : Q 2 i≤Q 2 (i+1) := by omega
  have he : K 2 (i+1)∣Q 2 i+returnRound i := by
    by_cases hd : K 2 (i+1)∣Q 2 i
    · rw [return_round_zero.mpr hd,Nat.add_zero];exact hd
    have hg := Nat.mod_lt (Q 2 i) (pitch_pos (by decide : 1<2) (by omega : 0< i+1))
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hv := return_step_dvd i
    rw [returnStep,returnRound,Nat.mod_eq_of_lt
      (by omega : K 2 (i+1)-Q 2 i%K 2 (i+1)<K 2 (i+1))] at hv
    rw [returnRound,Nat.mod_eq_of_lt
      (by omega : K 2 (i+1)-Q 2 i%K 2 (i+1)<K 2 (i+1))]
    split at hv <;> exact hv
  have hx : (Q 2 i+returnRound i)*a (i+1)≤a (2*i+1) := by
    by_contra! hg
    have hp := pitch_pos (by decide : 1<2) (by omega : 0< i+1)
    have hu := (after_spec (u:=a (2*i+1)) (Nat.mul_pos hp (positive (by omega)))).2.2
      _ (Nat.mul_dvd_mul_right he (a (i+1)))
    have hv := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0< i+1))
    rw [quotient_formula (by decide) (by omega : 3≤ i+1),Nat.mul_assoc _ (K 2 _)] at hv
    rw [show 2*(i+1)-1=2*i+1 by omega] at hv
    exact Nat.not_le_of_lt hv (by rw [Nat.succ_mul]; exact hu.mp hg)
  refine ⟨fun hp=>Nat.ne_of_gt hh (return_step_prime hi hp ht),hx,?_⟩
  rw [Nat.add_mul] at hx
  have hv := Nat.mul_le_mul_left (Q 2 i) (term_mono (by omega : i≤ i+1))
  rw [quot] at hv
  rw [Nat.mul_sub,quot]
  have hw := step_le (by omega : 3≤2*i+1)
  rw [Nat.add_sub_cancel] at hw
  omega

end A211384Rounding
#print axioms A211384Rounding.return_step_excess
