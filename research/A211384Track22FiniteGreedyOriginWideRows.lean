import A211384Track22FiniteGreedyOriginWideBridgeDescent

/-!
# Valuation excess at an arbitrary earlier divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_row_source (hi : 0< i) (t k m : Nat)
    (he : k+(i.log2+1)*m<(a i).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ k<(a u).factorization t ∧ m<(multiplier u).factorization t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hh : ∃ u,0<u ∧ u< i ∧ u∣i ∧ k+(u.log2+1)*m<(a u).factorization t
    · obtain ⟨u,hu,hl,hd,hw⟩ := hh
      obtain ⟨v,h₁,h₂,h₃⟩ := ih u hl hu hw
      exact ⟨v,h₁,Nat.dvd_trans h₂ hd,h₃⟩
    have hv : (modulus i).factorization t≤k+i.log2*m := by
      apply origin_modulus_bound hi
      intro u hu hl hd
      exact le_trans (Nat.le_of_not_lt (fun h=>hh ⟨u,hu,hl,hd,h⟩))
        (Nat.add_le_add_left (Nat.mul_le_mul_right m (tie_log_drop hu hl hd)) _)
    refine ⟨i,hi,Nat.dvd_refl _,lt_of_le_of_lt (Nat.le_add_right ..) he,?_⟩
    rw [←multiplier_eq hi,origin_value_mul (mul_pos_of_step hi) (modulus_pos _),
      Nat.add_mul,Nat.one_mul] at he
    omega

theorem origin_row_large_power (hi : 0< i) (hl : i≤n) (ht : Nat.Prime t)
    (he : k+(n.log2+1)*(Nat.lcmUpto b).factorization t<(a i).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ k<(a u).factorization t ∧
      t^((Nat.lcmUpto b).factorization t+1)∣multiplier u := by
  have h₁ : i.log2≤n.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hl
  obtain ⟨u,hu,hd,hh,hw⟩ := origin_row_source hi t k _
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) he)
  exact ⟨u,hu,hd,hh,(ht.pow_dvd_iff_le_factorization (mul_pos_of_step hu).ne').mpr hw⟩

end A211384Rounding
#print axioms A211384Rounding.origin_row_source
#print axioms A211384Rounding.origin_row_large_power
