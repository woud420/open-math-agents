import A211384Track22FiniteTieBoostFirst

/-!
# A new column has a joint source in two earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_column_fresh (hq : IsPrime q) (hi : 0< i)
    (hh : ¬Q i q∣b) (hv : ∀ j, 0<j → j< i → j∣i → Q j q∣b) :
    1<residual (Q i q) b ∧ residual (Q i q) b∣multiplier (q*i)*multiplier i := by
  have hp := hq.large
  have ha := q_pos hi (by omega : 0<q)
  have hg := Nat.pos_of_dvd_of_pos (residual_dvd (Q i q) b) ha
  have ht : ∀ r j, IsPrime r → i=r*j → Q j q∣b := by
    intro r j hr he
    have hj := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
    have hm := lt_index hr.large hj
    exact hv j hj (by omega) (by rw [he];exact Nat.dvd_mul_left ..)
  have hl : modulus (q*i)∣multiplier i*b*a q := by
    refine tie_lift_modulus hq hi ?_ (fun r j hr he => Nat.dvd_mul_left_of_dvd (ht r j hr he) _)
    rw [Nat.mul_assoc,←multiplier_eq hi]
    exact Nat.mul_dvd_mul_left _ (tie_lift_old hi ht)
  constructor
  · apply Nat.lt_of_le_of_ne hg
    intro he
    have hf := (residual_spec ha).mp (by rw [←he] : residual (Q i q) b∣1)
    rw [Nat.one_mul] at hf
    exact hh hf
  apply (residual_spec ha).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm i q,Nat.mul_assoc (multiplier (q*i)) (multiplier i),
    Nat.mul_assoc (multiplier (q*i)),←multiplier_eq (Nat.mul_pos (by omega) hi)]
  exact Nat.mul_dvd_mul_left _ hl

theorem tie_fresh_jump (hp : 3≤q) (hq : IsPrime q) (_hi : 0< i)
    (h : Q i (q-1)<Q i q) (_hj : 0<j) (hd : j∣i) (he : Q j q=Q j (q-1)) :
    Q j q ≤ Q i q-Q i (q-1) ∧ a j∣Q i q-Q i (q-1) ∧
      Q j q*a q+Q i (q-1)+a (i*(q-1))≤a (i*q) := by
  have h₁ := tie_carry_divisor hd (by omega : 0<q)
  have h₂ := tie_carry_divisor hd (by omega : 0<q-1)
  rw [←he] at h₂
  have hv := Nat.dvd_sub h₁ h₂
  have ht := Nat.le_of_dvd (by omega : 0<Q i q-Q i (q-1)) hv
  have hu : a j∣Q j q := by
    have hd := divides (Nat.dvd_mul_right j q)
    have hd' := divides (Nat.dvd_mul_right j (q-1))
    rw [←quot j q,prime_step hq hp,Nat.mul_succ] at hd
    rw [he,quot] at hd
    rw [he];exact (Nat.dvd_add_iff_right hd').mpr hd
  refine ⟨ht,Nat.dvd_trans hu hv,?_⟩
  have hm := Nat.mul_le_mul_right (a q) (show Q j q+Q i (q-1)≤Q i q by omega)
  have hs : Q i (q-1)*a q=a (i*(q-1))+Q i (q-1) := by
    rw [prime_step hq hp,Nat.mul_succ,quot]
  rw [Nat.add_mul,hs,quot i q] at hm
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_column_fresh
#print axioms A211384Rounding.tie_fresh_jump
