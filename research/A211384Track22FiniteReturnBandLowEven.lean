import A211384Track22FiniteReturnBandEven

/-!
# The three small logarithm ranges at least prime two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_even_special (hq : z^161≤q^41) (hz : 2310≤z) (hh : Nat.log 2 z=11) :
    2*(3^(2*4+(Nat.log 2 z+1))+3)*z≤q := by
  rw [hh]
  have h₀ := Nat.le_trans (by decide +kernel : (2*(3^(2*4+(11+1))+3))^41≤2310^120)
    (Nat.pow_le_pow_left hz 120)
  by_contra! ht
  have := Nat.pow_lt_pow_left ht (by decide : 41≠0)
  rw [Nat.mul_pow] at this
  have h₁ := Nat.mul_le_mul_right (z^41) h₀
  rw [←Nat.pow_add] at h₁
  exact Nat.not_le_of_lt this (Nat.le_trans h₁ hq)

theorem return_band_even_floor {S : Finset Nat} (hr : ∀ r∈S, Nat.Prime r ∧ 2<r)
    (hp : 2*(∏ r∈S,r)≤z) (hm : 4≤S.card) :
    2310*11^(S.card-4)≤z := by
  have ht := return_log_tail (u:=11) (S:=S) (T:={3,5,7,11}) (by decide) (by
    intro r h hh
    obtain ⟨h₁,h₂⟩ := hr _ h
    have hv : ∀ r∈Finset.range 11, Nat.Prime r → 2<r → r∈({3,5,7,11} : Finset Nat) := by
      decide +kernel
    exact Nat.le_of_not_lt fun hu=>hh (hv r (Finset.mem_range.mpr hu) h₁ h₂))
  change 11^S.card*1155≤11^4*(∏ r∈S, r) at ht
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hm
  rw [hl,Nat.pow_add,Nat.mul_assoc] at ht
  have hv := Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.le_of_mul_le_mul_left ht (by decide : 0<11^4))) hp
  rw [hl,Nat.add_sub_cancel_left]
  omega

theorem return_band_even_numbers {S : Finset Nat}
    (hz : 1140≤z) (hr : ∀ r∈S, Nat.Prime r ∧ 2<r) (hp : 2*(∏ r∈S,r)≤z) :
    147+130*S.card≤55*Nat.log 2 z ∨ S.card=4 ∧ 2310≤z ∧ Nat.log 2 z=11 ∨
      S.card=4 ∧ Nat.log 2 z=12 ∨ S.card=5 ∧ Nat.log 2 z=14 := by
  by_cases hm : 4≤S.card
  · have h₀ := return_band_even_floor hr hp hm
    have hi : 11+3*(S.card-4)≤Nat.log 2 z := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [Nat.pow_add,Nat.pow_mul]
      exact Nat.le_trans (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (by decide) _)) h₀
    have := Nat.le_mul_of_pos_right 2310 (Nat.pow_pos (by decide : 0<11) (n:=S.card-4))
    omega
  have : 10≤Nat.log 2 z := Nat.le_log_of_pow_le (by decide) (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.return_band_even_special
#print axioms A211384Rounding.return_band_even_floor
#print axioms A211384Rounding.return_band_even_numbers
