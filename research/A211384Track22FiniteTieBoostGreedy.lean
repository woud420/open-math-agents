import A211384Track22FiniteTieBoostOrigin

/-!
# A predecessor obstruction at a genuinely new quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_next_multiple (hi : 3≤ i) (hd : modulus i∣b) (hl : b<a i) :
    b≤a (i-1) := by
  obtain ⟨m,rfl⟩ := hd
  rw [recurrence hi,Nat.mul_comm (modulus i)] at hl
  have hu := Nat.lt_of_mul_lt_mul_right hl
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hu)) (Nat.div_mul_le_self ..)

theorem TieColumn.previous (h : TieColumn q z i) (hp : IsPrime q) (hq : 3≤q)
    (hd : a i∣Q i (q-1)) :
    Q i (q-1)≤ interior i q := by
  obtain ⟨hi,_,_,hh,hv,_⟩ := h
  have ht : modulus (q*i)∣Q i (q-1)*a q := by
    apply tie_lift_modulus hp (by omega) (Nat.dvd_mul_right_of_dvd hd _)
    intro r j hr he
    have hj := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
    have hl := lt_index hr.large hj
    have hh : j∣i := by rw [he];exact Nat.dvd_mul_left ..
    rw [(hv j hj (by omega) hh).1]
    exact tie_carry_divisor hh (by omega)
  have ha := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm i q] at ha
  have hv := Nat.le_mul_of_pos_right q (by omega : 0< i)
  have hw := tie_next_multiple (by omega) ht ha
  rw [prime_step hp hq,Nat.mul_succ,quot,Nat.mul_comm q i] at hw
  unfold interior;omega

theorem TieColumn.missing (h : TieColumn q z i) (htq : IsPrime q) (hq : 3≤q)
    (hd : ¬a i∣Q i (q-1)) :
    1<residual (a i) (Q i (q-1)) ∧
    residual (a i) (Q i (q-1))∣Nat.gcd (multiplier i) (a (q-1)) := by
  obtain ⟨hi,_,_,_,hv,_⟩ := h
  have hp := positive (by omega : 0< i)
  have hu := Nat.pos_of_dvd_of_pos (residual_dvd (a i) (Q i (q-1))) hp
  constructor
  · apply Nat.lt_of_le_of_ne hu
    intro he
    have := (residual_spec hp).mp (by rw [←he] : residual (a i) (Q i (q-1))∣1)
    rw [Nat.one_mul] at this
    exact hd this
  refine Nat.dvd_gcd ((residual_spec hp).mpr ?_) ((residual_spec hp).mpr ?_)
  · have hm : modulus i∣Q i (q-1) := by
      apply (part_spec ..).mpr
      intro j hj hl he
      obtain ⟨h₁,_,_,_⟩ := hv j hj hl he
      have ha := divides (Nat.dvd_mul_right j q)
      have hb := divides (Nat.dvd_mul_right j (q-1))
      rw [←quot j q,prime_step htq hq,Nat.mul_succ,h₁,quot] at ha
      exact Nat.dvd_trans ((Nat.dvd_add_iff_right hb).mpr ha) (tie_carry_divisor he (by omega))
    exact (multiplier_eq (by omega : 0< i)) ▸ Nat.mul_dvd_mul_left _ hm
  rw [Nat.mul_comm,quot]
  exact divides (Nat.dvd_mul_right ..)

end A211384Rounding
#print axioms A211384Rounding.tie_next_multiple
#print axioms A211384Rounding.TieColumn.previous
#print axioms A211384Rounding.TieColumn.missing
