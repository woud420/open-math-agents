import A211384Track22FiniteReturnSlopeOrder

/-!
# The minimum rounding increment at every nondecreasing step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Round the preceding doubling quotient up to the next admissible multiple
of the local pitch, allowing zero increment when it is already divisible. -/
def returnRound (i : Nat) :=
  (K 2 (i+1) - Q 2 i % K 2 (i+1)) % K 2 (i+1)

theorem return_round_lower (hk : 0<k) (hh : k∣y) (hi : x≤y) :
    x+(k-x%k)%k≤y := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (x%k)) with he|he
  · rwa [←he,Nat.sub_zero,Nat.mod_self,Nat.add_zero]
  have h₁ := Nat.div_add_mod x k
  have h₂ := Nat.mod_lt x hk
  have h₃ : x<y := Nat.lt_of_le_of_ne hi
    (fun ht=>by rw [ht,Nat.mod_eq_zero_of_dvd hh] at he;omega)
  have h₄ := ((after_spec (u:=x) hk).2.2 _ hh).mp h₃
  rw [afterGrid,roundTo,Nat.mul_comm (x/k)] at h₄
  rw [Nat.mod_eq_of_lt (by omega : k-x%k<k)]
  omega

theorem return_round_zero :
    returnRound i=0 ↔ K 2 (i+1)∣Q 2 i := by
  have hk := pitch_pos (by decide : 1<2) (by omega : 0< i+1)
  unfold returnRound
  rw [Nat.dvd_iff_mod_eq_zero]
  have ht := Nat.mod_lt (Q 2 i) hk
  by_cases hh : Q 2 i % K 2 (i+1)=0
  · simp [hh]
  rw [Nat.mod_eq_of_lt (by omega : K 2 (i+1)-Q 2 i%K 2 (i+1)<K 2 (i+1))]
  omega

theorem return_round_cost (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1)) :
    Q 2 i+returnRound i≤Q 2 (i+1) := by
  apply return_round_lower (pitch_pos (by decide) (by omega)) _ hh
  rw [quotient_formula (by decide : 1<2) (by omega : 3≤ i+1)]
  exact Nat.dvd_mul_left ..

end A211384Rounding
#print axioms A211384Rounding.return_round_lower
#print axioms A211384Rounding.return_round_zero
#print axioms A211384Rounding.return_round_cost
