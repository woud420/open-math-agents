import A211384Track22FiniteReturnSlopeNext

/-!
# An exact update whenever the odd-index increment is smaller than the new denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_step_dvd (i : Nat) : K 2 (i+1)∣Q 2 i+returnStep i := by
  let k := K 2 (i+1)
  have hk : 0<k := pitch_pos (by decide) (by omega)
  have hm : k∣Q 2 i+returnStep i := by
    have hd : k∣Q 2 i+(k-Q 2 i%k) := by
      rw [show Q 2 i+(k-Q 2 i%k)=afterGrid (Q 2 i) k by
        have := Nat.div_add_mod (Q 2 i) k
        have := Nat.mod_lt (Q 2 i) hk
        rw [afterGrid,roundTo,Nat.mul_comm (Q 2 i/k)]
        omega]
      exact (after_spec hk).2.1
    unfold returnStep returnRound
    split
    · exact hd
    by_cases ht : Q 2 i%k=0
    · change k ∣ Q 2 i+(k-Q 2 i%k)%k
      rw [ht,Nat.sub_zero,Nat.mod_self,Nat.add_zero]
      exact Nat.dvd_iff_mod_eq_zero.mpr ht
    change k ∣ Q 2 i+(k-Q 2 i%k)%k
    rw [Nat.mod_eq_of_lt (by omega : k-Q 2 i%k<k)]
    exact hd
  exact hm


theorem return_step_equal (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1))
    (hl : a (2*i+1)<(Q 2 i+returnStep i)*a (i+1)) :
    Q 2 (i+1)=Q 2 i+returnStep i := by
  let k := K 2 (i+1)
  have hk : 0<k := pitch_pos (by decide) (by omega)
  have hm := return_step_dvd i
  refine Nat.le_antisymm ?_ (return_step_cost hi hh)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i+1))
  rw [quotient_formula (by decide : 1<2) (by omega : 3≤ i+1),
      show 2*(i+1)-1=2*i+1 by omega,Nat.mul_assoc,Nat.succ_mul]
  exact ((after_spec (Nat.mul_pos hk (positive (by omega : 0< i+1)))).2.2 _
    (Nat.mul_dvd_mul_right hm _)).mp hl

theorem return_step_tiny (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1))
    (hl : a (2*i+1)-a (2*i)<a (i+1)) :
    Q 2 (i+1)=Q 2 i+returnStep i := by
  by_cases ha : 0<returnStep i
  · apply return_step_equal hi hh
    have h₁ := Nat.mul_le_mul_left (Q 2 i) (term_mono (by omega : i≤ i+1))
    have h₂ := Nat.le_mul_of_pos_left (a (i+1)) ha
    rw [quot] at h₁
    rw [Nat.add_mul]
    omega
  have ht : returnStep i=0 := by omega
  rw [ht,Nat.add_zero]
  exact ((return_step_zero hi hh).mp ht).symm

end A211384Rounding
#print axioms A211384Rounding.return_step_dvd
#print axioms A211384Rounding.return_step_equal
#print axioms A211384Rounding.return_step_tiny
