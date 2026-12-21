import A211384Track22FiniteGreedyOriginDebtColumn

/-!
# A missing column index is the only possible source of a new quotient level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_debt_gap (hp : IsPrime p) (hu : 0<u) (hd : u∣z) :
    a (p*u)∣a z*(∏ j∈originRows p u,originRawLow 0 p j) := by
  have hv := origin_debt_column hp hu
  change a (p*u)∣a z*originRawColumn 0 p u
  rw [hv,Nat.mul_comm (originDebtQ ..),←Nat.mul_assoc,Nat.mul_comm (a z)]
  exact Nat.dvd_mul_right_of_dvd (by rw [←quot p u];exact Nat.mul_dvd_mul_left _ (divides hd)) _

theorem origin_debt_range (hp : IsPrime p) (hi : 0< i)
    (hu : 0<u) (hd : u∣z) (hh : ¬p∣z/u) :
    a (p*u)∣Nat.lcm (a z) (a (p*i))*
      (∏ j∈originRows p u \ originRows p i,originRawLow 0 p j) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  induction u using Nat.strong_induction_on with
  | h u ih =>
    have hx := Nat.mul_pos hp' hu
    by_cases h₁ : u∣i
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ h₁))
        (Nat.dvd_lcm_right ..)) _
    have hu' : u∈originRows p u \ originRows p i :=
      Finset.mem_sdiff.mpr ⟨origin_rows_self hp.large hu,fun he=>h₁ ((origin_rows_iff hi).mp he).1⟩
    rw [←Finset.mul_prod_erase _ (originRawLow 0 p) hu',originRawLow,origin_raw_zero hx,
      Nat.mul_left_comm,←multiplier_eq hx]
    apply Nat.mul_dvd_mul_left
    apply (part_spec ..).mpr
    intro v hv hl hd'
    by_cases h₂ : v∣z
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (divides h₂) (Nat.dvd_lcm_left ..)) _
    have h₃ : p∣v := by
      by_contra he
      exact h₂ (Nat.dvd_trans ((hp.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hd') hd)
    obtain ⟨j,rfl⟩ := h₃
    have hj := Nat.pos_of_mul_pos_left hv
    have hj' := Nat.dvd_of_mul_dvd_mul_left hp' hd'
    have h₄ := Nat.lt_of_mul_lt_mul_left hl
    have h₅ := Nat.dvd_trans hj' hd
    have h₆ : ¬p∣z/j := by
      intro hs
      exact h₂ (by rw [Nat.mul_comm];exact (Nat.dvd_div_iff_mul_dvd h₅).mp hs)
    apply Nat.dvd_trans (ih j h₄ hj h₅ h₆)
    apply Nat.mul_dvd_mul_left
    apply Finset.prod_dvd_prod_of_subset
    intro w hw
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    have he : ¬p∣u/j := by
      intro he
      exact h₆ ((Nat.dvd_div_iff_mul_dvd h₅).mpr
        (Nat.dvd_trans ((Nat.dvd_div_iff_mul_dvd hj').mp he) hd))
    exact Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (Nat.le_of_dvd hj
      ((origin_rows_iff hj).mp hw).1) h₄).ne,Finset.mem_sdiff.mpr
      ⟨origin_rows_child hu hj' he hp hw,hn⟩⟩

end A211384Rounding
#print axioms A211384Rounding.origin_debt_range
