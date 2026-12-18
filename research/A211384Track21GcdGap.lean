import A211384Track21GcdSieve

/-!
# Arithmetic of the spacing and odd opposite cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_gap_six (h : Aligned n p q l V) (hl : l=2^k) (hk : 2≤k) :
    6∣q-p ∧ q-p ≠ l := by
  have he : 2∣k := by
    by_cases hk' : k=2
    · omega
    exact dvd_trans (by decide : 2∣4) (aligned_exponent h hl (by omega))
  have hr : l%3=1 := by
    obtain ⟨x,rfl⟩ := he
    rw [hl,pow_mul,Nat.pow_mod]
    norm_num
  have hp := h.limits.1
  have hq := h.order
  have hp' := h.left.eq_two_or_odd.resolve_left (by omega)
  have hq' := h.right.eq_two_or_odd.resolve_left (by omega)
  have h₁ : p%3≠0 := by
    intro h₀
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.left).mp (Nat.dvd_of_mod_eq_zero h₀)
    omega
  have h₂ : q%3≠0 := by
    intro h₀
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.right).mp (Nat.dvd_of_mod_eq_zero h₀)
    omega
  have h₃ := congrArg (·%3) h.cofactor.1
  rw [Nat.mul_mod,hr,one_mul,Nat.mod_mod] at h₃
  have h₄ := congrArg (·%3) h.cofactor.2.1
  rw [Nat.mul_mod,show (l+1)%3=2 by omega] at h₄
  have h₅ := Nat.mod_lt (q-p) (by decide : 0<3)
  generalize (q-p)%3=m at h₃ h₄ h₅
  interval_cases m <;> omega

theorem aligned_factor_order (hl : l=2^k) (hk : 0<k)
    (hr : r.Prime) (hd : r∣l+1) (hc : 2^c∣k) : 2^(c+1)∣r-1 := by
  have ht : 2∣l := hl.symm ▸ dvd_pow_self _ hk.ne'
  have hr' : r≠2 := by rintro rfl;omega
  have h₂ : (2:ZMod r) ≠ 0 := by
    intro h
    have he : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    exact hr' ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp he)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨w,hw⟩ := hc
  let x := (2:ZMod r)^w
  have hx : x^(2^c) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hl,hw,mul_comm (2^c),pow_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hxn : x ≠ 0 := pow_ne_zero _ h₂
  have ho : orderOf x=2^(c+1) := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by positivity) ?_ ?_
    · rw [pow_succ, pow_mul,hx]
      norm_num
    intro s hs hsd
    have he := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow hsd)
    rw [he,pow_succ,Nat.mul_div_cancel _ (by decide),hx]
    exact fun h => h₂ (by linear_combination -h)
  rw [←ho]
  exact ZMod.orderOf_dvd_card_sub_one hxn

end A211384Track20
#print axioms A211384Track20.aligned_gap_six
#print axioms A211384Track20.aligned_factor_order
