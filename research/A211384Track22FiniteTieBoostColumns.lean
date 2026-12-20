import A211384Track22FiniteTieBoostLift

/-!
# A necessary strict increase from q−1 to q at some proper deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_column (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^7≤q) : ∃ r i, IsPrime r ∧ z=r*i ∧ 1< i ∧ Q i (q-1)<Q i q ∧
      ¬Q i q∣Q z (q-1) := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  obtain ⟨ha,_,hm⟩ := h.step_resets (by omega) hc hs hf
  have hp : ¬Q z q∣Q z (q-1) := fun hd => Nat.not_le_of_lt
    (h.tie_carry_top hz hc hs hf hq) (Nat.le_of_dvd (q_pos (by omega) (by omega)) hd)
  by_contra! hh
  apply hp (tie_lift_reset h.pair.right (by omega : 0<z) ha hm ?_)
  intro r i ht he
  have hi := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have hd : i∣z := by rw [he];exact Nat.dvd_mul_left ..
  have hl := Nat.le_of_dvd (by omega : 0<z) hd
  by_cases hi' : i=1
  · rw [hi']
    have := quot 1 q
    rw [Nat.one_mul] at this
    have hu := Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<q))
      (show Q 1 q*a q=1*a q by omega)
    rw [hu];exact one_dvd _
  rcases Nat.eq_or_lt_of_le (h.tie_carry hz hc hs hf hq hi hl) with hy|hy
  · rw [←hy];exact tie_carry_divisor hd (by omega)
  exact hh r i ht he (by omega) hy

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_column
