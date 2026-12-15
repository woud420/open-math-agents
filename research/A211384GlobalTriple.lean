import A211384AdjacentPack
import A211384ChebPrime

/-!
# A uniform lower bound for tripling an index

A prime t strictly between x and 3x/2 gives a(3x)>3a(x).
Divisibility improves the factor to four. Use the explicit Chebyshev
bound beyond 210 million and a short list of primes below it.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private def primes : List ℕ :=
  [11,13,19,23,31,43,61,89,131,193,283,421,631,941,1409,2113,3169,4751,7121,
    10667,15991,23981,35969,53951,80923,121379,182059,273083,409609,614413,
    921611,1382393,2073563,3110339,4665499,6998221,10497299,15745943,
    23618891,35428333,53142491,79713707,119570551,179355823,269033731]

private def check : ℕ → List ℕ → Bool
  | x, [] => decide (210000000≤x)
  | x, t::ts => decide (2≤t ∧ t.minFac=t ∧ 2*t<3*x) && check t ts

private theorem sound (ts : List ℕ) {x m : ℕ} (h : check m ts=true)
    (hl : m≤x) (hu : x<210000000) : ∃ t, Nat.Prime t ∧ x<t ∧ 2*t<3*x := by
  induction ts generalizing m with
  | nil => simp [check] at h;omega
  | cons t ts ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases ht : x<t
    · exact ⟨t,Nat.prime_def_minFac.mpr ⟨h.1.1,h.1.2.1⟩,ht,h.1.2.2.trans_le (by omega)⟩
    exact ih h.2 (by omega)

theorem between {x : ℕ} (hx : 8≤x) : ∃ t, Nat.Prime t ∧ x<t ∧ 2*t<3*x := by
  by_cases h : 210000000≤x
  · exact A211384Cheb.between h
  exact sound primes (by decide +kernel : check 8 primes=true) hx (by omega)

theorem triple {x : ℕ} (hx : 0<x) : 4*a x≤a (3*x) := by
  by_cases hs : x<8
  · exact (show ∀ z : Fin 8, 0<z.val → 4*a z.val≤a (3*z.val) by decide +kernel) ⟨x,hs⟩ hx
  obtain ⟨t,hp,ht,ht'⟩ := between (by omega : 8≤x)
  have h₀ := prime_multiple hp (by omega)
  have h₁ : 3≤ mult 2 t := Nat.le_of_dvd ((by decide : 0<2).trans_le
    (mult_lower hp.pos 2)) h₀
  have h₂ := Nat.mul_le_mul_right (a t) h₁
  rw [←mult_eq] at h₂
  have h₃ := ((Nat.mul_lt_mul_of_pos_left (increasing ht) (by decide : 0<3)).trans_le h₂).trans
    (increasing ht')
  rw [mult_eq] at h₃ ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₃)

def Scale (s C : ℕ) := ∀ x, 0<x → C*a x≤a (s*x)

theorem power_scale (r : ℕ) : Scale (3^r) (4^r) := by
  intro x hx
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (triple (by positivity))

theorem grow {x : ℕ} (hx : 0<x) (r : ℕ) : (r+4)*a x≤a ((r+3)*x) := by
  induction r with
  | zero => exact triple hx
  | succ r ih =>
    have h := ih.trans_lt (increasing
      (Nat.mul_lt_mul_of_pos_right (show r+3<r+1+3 by omega) hx))
    rw [mult_eq] at h ⊢
    have h₀ := Nat.lt_of_mul_lt_mul_right h
    exact Nat.mul_le_mul_right _ (by omega)

theorem scale_large {r : ℕ} (hr : 243≤r) : Scale r (3*r+2) := by
  intro x hx
  have h₀ : 3≤r/81 := by omega
  have h₁ := grow hx (r/81-3)
  rw [Nat.sub_add_cancel h₀,show r/81-3+4=r/81+1 by omega] at h₁
  have h₂ := power_scale 4 _ (Nat.mul_pos (by omega : 0<r/81) hx)
  have h₃ := (Nat.mul_le_mul_left 256 h₁).trans h₂
  rw [←mul_assoc,←mul_assoc (3^4)] at h₃
  exact (Nat.mul_le_mul_right _ (by omega : 3*r+2≤256*(r/81+1))).trans
    (h₃.trans (increasing.monotone (Nat.mul_le_mul_right _ (by
      change 81*(r/81)≤r
      omega))))

#print axioms between
#print axioms triple
#print axioms scale_large
end A211384Global
