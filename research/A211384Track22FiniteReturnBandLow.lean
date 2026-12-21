import A211384Track22FiniteReturnBandPrimes

/-!
# The direct logarithmic estimate for odd primes below thirty-two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_small_primes (hz : 1140≤z) {S : Finset Nat} (hr : ∀ r∈S, Nat.Prime r ∧ s<r)
    (hp : s*(∏ r∈S,r)≤z) (hs : Nat.Prime s) (hl : 3≤s) (hu : s<32) :
    ReturnPlain (Nat.log 2 s) (Nat.log 2 z) S.card := by
  have hj : 10≤Nat.log 2 z := Nat.le_log_of_pow_le (by decide) (by omega)
  have aux (w i : Nat) (hw : w≤s) (hi : s<2^(i+1))
      (hh : ReturnPlain i (Nat.log 2 z) S.card)
      (hw' : 2^i≤w) : ReturnPlain (Nat.log 2 s) (Nat.log 2 z) S.card := by
    rw [Nat.le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hi))
      (Nat.le_log_of_pow_le (by decide) (Nat.le_trans hw' hw))]
    exact hh
  have hr' (w : Nat) (hw : w≤s) (r : Nat) (h : r∈S) : Nat.Prime r ∧ w<r :=
    ⟨(hr r h).1,Nat.lt_of_le_of_lt hw (hr r h).2⟩
  have hp' (w : Nat) (hw : w≤s) := Nat.le_trans (Nat.mul_le_mul_right (∏ r∈S,r) hw) hp
  by_cases hu1 : s<4
  · apply aux 3 1 hl hu1 _ (by decide)
    have hh := return_band_tail (hr' _ hl) (hp' _ hl) (u:=16) (t:=4) (k:=1) (d:=3)
      (T:={5,7,11,13}) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide)
    unfold ReturnPlain
    omega
  have h1 : 5≤s := by
    by_contra! hh
    interval_cases s
    revert hs
    decide
  by_cases hu2 : s<8
  · apply aux 5 2 h1 hu2 _ (by decide)
    have hh := return_band_tail (hr' _ h1) (hp' _ h1) (u:=16) (t:=4) (k:=1) (d:=0)
      (T:={7,11,13}) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide)
    unfold ReturnPlain
    omega
  have h2 : 11≤s := by
    by_contra! hh
    interval_cases s <;> revert hs <;> decide
  by_cases hu3 : s<16
  · apply aux 11 3 h2 hu3 _ (by decide)
    have hh := return_band_tail (hr' _ h2) (hp' _ h2) (u:=24) (t:=9) (k:=2) (d:=0)
      (T:={13,17,19,23}) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide)
    unfold ReturnPlain
    omega
  have h3 : 17≤s := by
    by_contra! hh
    interval_cases s
    revert hs
    decide
  apply aux 17 4 h3 hu _ (by decide)
  have hh := return_band_tail (hr' _ h3) (hp' _ h3) (u:=46) (t:=11) (k:=2) (d:=1)
    (T:={19,23,29,31,37,41,43}) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide)
  unfold ReturnPlain
  omega

end A211384Rounding
#print axioms A211384Rounding.return_band_small_primes
