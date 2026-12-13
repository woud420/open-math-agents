import A211384IntervalCosts
import A211384MillionData

/-!
# Unconditional cubic growth at prime squares through 144900² using the larger lookup

Take the lcm of earlier values at multiples of p±1 dividing p²−1.
One extra candidate handles each of five remaining cases. Every candidate
is checked for positivity, divisibility and availability in the earlier
prefix before its value is used. This bound needs no unit-step or
prime-power hypothesis.
-/

namespace A211384CubicData
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
open A211384Million (lookup)
open A211384Certificate (prime)

set_option maxHeartbeats 18000000
set_option maxRecDepth 22000

private def part (p d : ℕ) : ℕ :=
  if 0 < d ∧ d ≤ 500000 ∧ d ∣ p^2-1 then lookup d else 1

private def extra : ℕ → ℕ
  | 35531 => 492184
  | 125551 => 493830
  | 127681 => 446887
  | 129841 => 324605
  | 140401 => 351005
  | _ => 1

private def lower (p : ℕ) : ℕ → ℕ
  | 0 => part p (extra p)
  | i+1 =>
    Nat.lcm (lower p i)
      (Nat.lcm (part p ((i+1)*(p-1))) (part p ((i+1)*(p+1))))

private theorem part_dvd (hf : ∀ n, 0 < n → n ≤ 500000 → lookup n = a n) (p d : ℕ) : part p d ∣ a (p^2-1) := by
  unfold part
  split
  · rename_i h
    rw [hf d h.1 h.2.1]
    exact term_dvd h.2.2
  exact one_dvd _

private theorem lower_dvd (hf : ∀ n, 0 < n → n ≤ 500000 → lookup n = a n) (p i : ℕ) : lower p i ∣ a (p^2-1) := by
  induction i with
  | zero => exact part_dvd hf ..
  | succ i ih =>
    rw [lower,Nat.lcm_dvd_iff,Nat.lcm_dvd_iff]
    exact ⟨ih,part_dvd hf ..,part_dvd hf ..⟩

private def row (p : ℕ) : Bool :=
  !prime p || lookup p ^ 3 < lower p 4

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

private theorem step0 : scan 31250 3650 = true := by decide +kernel

private theorem step1 : scan 31250 8650 = true := by
  refine append (k:=5000) step0 ?_
  decide +kernel

private theorem step2 : scan 31250 13650 = true := by
  refine append (k:=5000) step1 ?_
  decide +kernel

private theorem step3 : scan 31250 18650 = true := by
  refine append (k:=5000) step2 ?_
  decide +kernel

private theorem step4 : scan 31250 23650 = true := by
  refine append (k:=5000) step3 ?_
  decide +kernel

private theorem step5 : scan 31250 28650 = true := by
  refine append (k:=5000) step4 ?_
  decide +kernel

private theorem step6 : scan 31250 33650 = true := by
  refine append (k:=5000) step5 ?_
  decide +kernel

private theorem step7 : scan 31250 38650 = true := by
  refine append (k:=5000) step6 ?_
  decide +kernel

private theorem step8 : scan 31250 43650 = true := by
  refine append (k:=5000) step7 ?_
  decide +kernel

private theorem step9 : scan 31250 48650 = true := by
  refine append (k:=5000) step8 ?_
  decide +kernel

private theorem step10 : scan 31250 53650 = true := by
  refine append (k:=5000) step9 ?_
  decide +kernel

private theorem step11 : scan 31250 58650 = true := by
  refine append (k:=5000) step10 ?_
  decide +kernel

private theorem step12 : scan 31250 63650 = true := by
  refine append (k:=5000) step11 ?_
  decide +kernel

private theorem step13 : scan 31250 68650 = true := by
  refine append (k:=5000) step12 ?_
  decide +kernel

private theorem step14 : scan 31250 73650 = true := by
  refine append (k:=5000) step13 ?_
  decide +kernel

private theorem step15 : scan 31250 78650 = true := by
  refine append (k:=5000) step14 ?_
  decide +kernel

private theorem step16 : scan 31250 83650 = true := by
  refine append (k:=5000) step15 ?_
  decide +kernel

private theorem step17 : scan 31250 88650 = true := by
  refine append (k:=5000) step16 ?_
  decide +kernel

private theorem step18 : scan 31250 93650 = true := by
  refine append (k:=5000) step17 ?_
  decide +kernel

private theorem step19 : scan 31250 98650 = true := by
  refine append (k:=5000) step18 ?_
  decide +kernel

private theorem step20 : scan 31250 103650 = true := by
  refine append (k:=5000) step19 ?_
  decide +kernel

private theorem step21 : scan 31250 108650 = true := by
  refine append (k:=5000) step20 ?_
  decide +kernel

private theorem step22 : scan 31250 113650 = true := by
  refine append (k:=5000) step21 ?_
  decide +kernel

variable (hf : ∀ n, 0 < n → n ≤ 500000 → lookup n = a n)
include hf

theorem predecessor {p : ℕ} (hp : p.Prime) (hl : 31250 < p) (hu : p ≤ 144900) :
    (a p)^3 < a (p^2-1) := by
  have hr := sound step22 hl hu
  rw [row,A211384Stream.prime_passes hp (by omega)] at hr
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at hr
  rw [hf p hp.pos (by omega)] at hr
  have hp2 : 3 ≤ p^2 := by nlinarith
  exact hr.trans_le (Nat.le_of_dvd (positive _ (by omega)) (lower_dvd hf _ _))

theorem multiplier {p H : ℕ} (hp : p.Prime) (hl : 31250 < p) (hu : p ≤ 144900)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    a p+1 < H := by
  have h := predecessor hf hp hl hu
  by_contra! h'
  have h₁ := Nat.mul_le_mul_left (a (p-1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left (a p) h') 1)
  have h₂ : a (p-1)*(a p*(a p+1)+1)+1 = (a p)^3 := by
    rw [OMA.A211384.prime_increment p (by omega) hp]
    ring
  omega

theorem square {p : ℕ} (hp : p.Prime) (hl : 31250 < p) (hu : p ≤ 144900) :
    (a p)^3 < a (p^2) :=
  (predecessor hf hp hl hu).trans (increasing (by
    have hp2 : 3 ≤ p^2 := by nlinarith
    omega))

end A211384CubicData
