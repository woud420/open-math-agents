import A211384Track22FiniteTieBoostColumns

/-!
# The first increase must be funded by an earlier greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_column_first (hq : IsPrime q) (hi : 0< i)
    (hu : a i∣b*a q) (hh : ¬Q i q∣b)
    (hv : ∀ j, 0<j → j< i → j∣i → Q j q∣b) :
    1<residual (Q i q) b ∧ residual (Q i q) b∣multiplier (q*i) := by
  have hp := hq.large
  have ha := q_pos hi (by omega : 0<q)
  have hb := Nat.pos_of_dvd_of_pos (residual_dvd (Q i q) b) ha
  have hl : modulus (q*i)∣b*a q := by
    refine tie_lift_modulus hq hi hu ?_
    intro r j hr he
    have hj := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
    have hm := lt_index hr.large hj
    exact hv j hj (by omega) (by rw [he];exact Nat.dvd_mul_left ..)
  constructor
  · apply Nat.lt_of_le_of_ne hb
    intro he
    have hf := (residual_spec ha).mp (by rw [←he] : residual (Q i q) b∣1)
    rw [Nat.one_mul] at hf
    exact hh hf
  apply (residual_spec ha).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm i q,Nat.mul_assoc,←multiplier_eq (Nat.mul_pos (by omega) hi)]
  exact Nat.mul_dvd_mul_left _ hl

theorem tie_column_old (_hp : 1<q) (hi : i∣z) (he : a q=a (q-1)+1)
    (hv : a i∣a q) :
    a i∣Q z (q-1) := by
  have hh : Nat.Coprime (a q) (a (q-1)) := by rw [he];simp
  apply (Nat.Coprime.of_dvd_left hv hh).dvd_of_dvd_mul_right
  rw [quot]
  exact divides (Nat.dvd_trans hi (Nat.dvd_mul_right ..))

end A211384Rounding
#print axioms A211384Rounding.tie_column_first
#print axioms A211384Rounding.tie_column_old
