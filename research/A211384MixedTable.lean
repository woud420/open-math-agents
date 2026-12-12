import A211384BaseFilter

/-! # Arithmetic tests for exponents with at most one prime divisor above 3 -/

namespace A211384Mixed
open A211384Fifty A211384Base
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

private def power (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let u := power b m k (n/2)
    (u*u * (if n%2=0 then 1 else b)) % m

private theorem power_eq (b m k n : ℕ) (hn : n < 2^k) :
    (power b m k n : ZMod m) = (b:ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this,power,pow_zero,Nat.cast_one]
  | succ k ih =>
    have h := ih (n/2) (by rw [pow_succ] at hn; omega)
    rw [power, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_mul,h,← pow_add]
    split
    · rw [Nat.cast_one,mul_one,show n/2+n/2 = n by omega]
    · rw [← pow_succ,show n/2+n/2+1 = n by omega]

def difference (x : ℕ) :=
  let t := (6:ℕ)^207
  x - x.gcd (power 4 x (Nat.log2 t + 1) t + x - 1)

def bound (x y : ℕ) := 6 * Nat.gcd (difference x) (difference y)

private theorem difference_aux {x : ℕ} (hx : 0 < x) (t : ℕ) :
    x.gcd (power 4 x (Nat.log2 t + 1) t + x - 1) = x.gcd (4^t-1) := by
  let u := power 4 x (Nat.log2 t + 1) t
  have he : u ≡ 4^t [MOD x] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact power_eq 4 x _ t Nat.lt_log2_self
  have he' : u + x - 1 ≡ 4^t - 1 [MOD x] :=
    Nat.ModEq.sub (by omega) (Nat.one_le_pow _ _ (by decide))
      ((show u+x ≡ u [MOD x] from Nat.add_mod_right ..).trans he) (Nat.ModEq.refl 1)
  exact (Nat.gcd_comm ..).trans (he'.gcd_eq.trans (Nat.gcd_comm ..))

theorem difference_eq {x : ℕ} (hx : 0 < x) :
    difference x = x - x.gcd (4^(6^207)-1) :=
  congrArg (x - ·) (difference_aux hx _)

/-- Entries that require separate order checks or survive the test. -/
def special (d : ℕ) : Bool :=
  d == 5 || d == 7 || d == 13 || d == 35 || d == 41 || d == 43 || d == 47 ||
  d == 53 || d == 61 || d == 65 || d == 67 || d == 73 || d == 89 || d == 101 ||
  d == 173 || d == 271 || d == 601

private def row (d : ℕ) : Bool :=
  let x := lookup (2*d)
  let y := lookup d
  x%2 == 0 || (d ≤ 601 && special d) || test x (bound x y)

private def block (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block s i && row (3+2*(s+i))

private theorem append {s i len : ℕ} (h : block s i = true)
    (h' : block (s+i) len = true) : block s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem step1 : block 0 500 = true := by decide +kernel

private theorem step2 : block 0 1000 = true := by
  exact append (len:=500) step1 (by decide +kernel)

private theorem step3 : block 0 1500 = true := by
  exact append (len:=500) step2 (by decide +kernel)

private theorem step4 : block 0 2000 = true := by
  exact append (len:=500) step3 (by decide +kernel)

private theorem step5 : block 0 2500 = true := by
  exact append (len:=500) step4 (by decide +kernel)

private theorem step6 : block 0 3000 = true := by
  exact append (len:=500) step5 (by decide +kernel)

private theorem step7 : block 0 3500 = true := by
  exact append (len:=500) step6 (by decide +kernel)

private theorem step8 : block 0 4000 = true := by
  exact append (len:=500) step7 (by decide +kernel)

private theorem step9 : block 0 4500 = true := by
  exact append (len:=500) step8 (by decide +kernel)

private theorem step10 : block 0 5000 = true := by
  exact append (len:=500) step9 (by decide +kernel)

private theorem step11 : block 0 5500 = true := by
  exact append (len:=500) step10 (by decide +kernel)

private theorem step12 : block 0 6000 = true := by
  exact append (len:=500) step11 (by decide +kernel)

private theorem step13 : block 0 6500 = true := by
  exact append (len:=500) step12 (by decide +kernel)

private theorem step14 : block 0 7000 = true := by
  exact append (len:=500) step13 (by decide +kernel)

private theorem step15 : block 0 7500 = true := by
  exact append (len:=500) step14 (by decide +kernel)

private theorem step16 : block 0 8000 = true := by
  exact append (len:=500) step15 (by decide +kernel)

private theorem step17 : block 0 8500 = true := by
  exact append (len:=500) step16 (by decide +kernel)

private theorem step18 : block 0 9000 = true := by
  exact append (len:=500) step17 (by decide +kernel)

private theorem step19 : block 0 9500 = true := by
  exact append (len:=500) step18 (by decide +kernel)

private theorem step20 : block 0 10000 = true := by
  exact append (len:=500) step19 (by decide +kernel)

private theorem step21 : block 0 10500 = true := by
  exact append (len:=500) step20 (by decide +kernel)

private theorem step22 : block 0 11000 = true := by
  exact append (len:=500) step21 (by decide +kernel)

private theorem step23 : block 0 11500 = true := by
  exact append (len:=500) step22 (by decide +kernel)

private theorem step24 : block 0 12000 = true := by
  exact append (len:=500) step23 (by decide +kernel)

private theorem step25 : block 0 12499 = true := by
  exact append (len:=499) step24 (by decide +kernel)

private theorem row_of_block {s i j : ℕ} (h : block s i = true) (hj : j < i) :
    row (3+2*(s+j)) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases he : j = i
    · rw [he]; exact h.2
    · exact ih h.1 (by omega)

theorem tested {d : ℕ} (ho : Odd d) (hl : 2 ≤ d) (hu : d ≤ 25000)
    (h2 : ¬ 2 ∣ lookup (2*d)) (hs : special d ≠ true) :
    test (lookup (2*d)) (bound (lookup (2*d)) (lookup d)) = true := by
  obtain ⟨i,hi⟩ := ho
  have h := row_of_block (j:=(d-3)/2) step25 (by omega)
  rw [show 3+2*(0+(d-3)/2)=d by omega,row] at h
  have h2' : lookup (2*d) % 2 ≠ 0 := fun e => h2 (Nat.dvd_of_mod_eq_zero e)
  simp [hs,h2'] at h
  exact h

end A211384Mixed
