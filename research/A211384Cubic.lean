import A211384IntervalCosts

/-!
# Unconditional cubic growth at prime squares through 31250²

Take the lcm of earlier values at multiples of p±1 dividing p²−1.
The additional candidate 9(p+1)/2 handles p = 22303. Every candidate
is checked for positivity, divisibility and availability in the earlier
prefix before its value is used. This bound needs no unit-step or
prime-power hypothesis.
-/

namespace A211384Cubic
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
open A211384Stream (lookup)
open A211384Certificate (prime)

set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

private def part (p d : ℕ) : ℕ :=
  if 0 < d ∧ d ≤ 125000 ∧ d ∣ p^2-1 then lookup d else 1

private def lower (p : ℕ) : ℕ → ℕ
  | 0 => part p (9*(p+1)/2)
  | i+1 =>
    Nat.lcm (lower p i)
      (Nat.lcm (part p ((i+1)*(p-1))) (part p ((i+1)*(p+1))))

private theorem part_dvd (p d : ℕ) : part p d ∣ a (p^2-1) := by
  unfold part
  split
  · rename_i h
    rw [(A211384Stream.prefix_exact d h.1 h.2.1).1]
    exact term_dvd h.2.2
  exact one_dvd _

private theorem lower_dvd (p i : ℕ) : lower p i ∣ a (p^2-1) := by
  induction i with
  | zero => exact part_dvd ..
  | succ i ih =>
    rw [lower,Nat.lcm_dvd_iff,Nat.lcm_dvd_iff]
    exact ⟨ih,part_dvd ..,part_dvd ..⟩

private def row (p : ℕ) : Bool :=
  !prime p || lookup p ^ 3 < lower p 12

private def scan (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scan s i && row (s+i+1)

private theorem append {s i k : ℕ} (h : scan s i = true)
    (h' : scan (s+i) k = true) : scan s (i+k) = true := by
  induction k with
  | zero => exact h
  | succ j ih =>
    rw [scan,Bool.and_eq_true] at h'
    rw [Nat.add_succ,scan,ih h'.1,← Nat.add_assoc s i j,h'.2]
    rfl

private theorem sound {s k : ℕ} (h : scan s k = true) {p : ℕ}
    (h₁ : s < p) (h₂ : p ≤ s+k) : row p = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_ne p (s+k+1) with rfl|h'
    · exact h.2
    exact ih h.1 (by omega)

private theorem step0 : scan 500 750 = true := by decide +kernel

private theorem step1 : scan 500 5750 = true := by
  refine append (k:=5000) step0 ?_
  decide +kernel

private theorem step2 : scan 500 10750 = true := by
  refine append (k:=5000) step1 ?_
  decide +kernel

private theorem step3 : scan 500 15750 = true := by
  refine append (k:=5000) step2 ?_
  decide +kernel

private theorem step4 : scan 500 20750 = true := by
  refine append (k:=5000) step3 ?_
  decide +kernel

private theorem step5 : scan 500 25750 = true := by
  refine append (k:=5000) step4 ?_
  decide +kernel

private theorem step6 : scan 500 30750 = true := by
  refine append (k:=5000) step5 ?_
  decide +kernel

theorem predecessor {p : ℕ} (hp : p.Prime) (hl : 500 < p) (hu : p ≤ 31250) :
    (a p)^3 < a (p^2-1) := by
  have hr := sound step6 hl hu
  rw [row,A211384Stream.prime_passes hp hl] at hr
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at hr
  rw [(A211384Stream.prefix_exact p hp.pos (by omega)).1] at hr
  have hp2 : 3 ≤ p^2 := by nlinarith
  exact hr.trans_le (Nat.le_of_dvd (positive _ (by omega)) (lower_dvd _ _))

theorem multiplier {p H : ℕ} (hp : p.Prime) (hl : 500 < p) (hu : p ≤ 31250)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    a p+1 < H := by
  have h := predecessor hp hl hu
  by_contra! h'
  have h₁ := Nat.mul_le_mul_left (a (p-1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left (a p) h') 1)
  have h₂ : a (p-1)*(a p*(a p+1)+1)+1 = (a p)^3 := by
    rw [OMA.A211384.prime_increment p (by omega) hp]
    ring
  omega

theorem square {p : ℕ} (hp : p.Prime) (hl : 500 < p) (hu : p ≤ 31250) :
    (a p)^3 < a (p^2) :=
  (predecessor hp hl hu).trans (increasing (by
    have hp2 : 3 ≤ p^2 := by nlinarith
    omega))

end A211384Cubic
