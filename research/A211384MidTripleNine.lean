import A211384MidTripleChain

/-!
# A ninefold multiplier using ten divisors of 44414370
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private def block (t : ℕ) : List ℕ → ℕ
  | [] => readTerm t
  | x::xs => (readTerm x).lcm (block t xs)

private theorem block_dvd {t : ℕ} (ht : 0<t) (hu : t≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣9*t)
    (hb : 0<block t xs) : block t xs ∣ a (9*t) := by
  induction xs with
  | nil =>
    rw [block] at hb ⊢
    rw [readTerm_eq ht hu hb.ne']
    exact term_dvd (dvd_mul_left ..)
  | cons x xs ih =>
    rw [block] at hb ⊢
    have hx : readTerm x≠0 := by intro h;rw [h,Nat.lcm_zero_left] at hb;omega
    have hx' : 0<block t xs := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.lcm_zero_right] at hb
      omega
    obtain ⟨h₁,h₂,h₃⟩ := hc x (by simp)
    rw [readTerm_eq h₁ h₂ hx]
    exact Nat.lcm_dvd (term_dvd h₃) (ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hx')

private theorem beyond (ht : 0<x) (hu : x≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣9*x)
    (hb : 2^B*readTerm x<block x xs) : 2^B < mult 9 x := by
  have hd : readTerm x≠0 := by
    intro hz
    have h : block x xs=0 := by
      clear hc hb
      induction xs with
      | nil => exact hz
      | cons i xs ih => rw [block,ih,Nat.lcm_zero_right]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [←mult_eq,←readTerm_eq ht hu hd]
  exact hb.trans_le (Nat.le_of_dvd (pos _ (by omega)) (block_dvd ht hu hc (by omega)))

set_option exponentiation.threshold 4000

set_option maxHeartbeats 90000000 in
theorem large_nine : 2^3663 < mult 9 4934930 :=
  beyond (xs:=[4441437,4037670,3416490,3172455,2960958,2612610,2114970,1531530,1268982])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem small_nine : 2^390 < mult 9 50000 :=
  beyond (xs:=[450000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem middle_nine : 2^882 < mult 9 250000 :=
  beyond (xs:=[2250000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem lift_nine (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 4074≤q) (hn : 300*x≤q*r) (hx : 1<x)
    (he : ¬Decrease (2*(3*q*r))) (hv : mult 2 (3*q*r)=2)
    (h : (2*B)^4 ≤ mult 9 x) :
    B*common 3 q r < cost 3 q r := by
  have h₀ := low_double ((show 7≤8 by decide).trans (eight Nat.prime_three hq hr)) hv
  have hs := nine_bound hq₀ hr.one_lt he (charge Nat.prime_three hq hr he (by omega) hv)
    (common_pos (by decide) _ hr.pos) hx hn
  have ha := Nat.mul_le_mul_left (common 3 q r^4) h
  by_contra! hc
  have hb := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) 4
  rw [←mul_assoc 2 B,mul_pow (2*B),mul_comm ((2*B)^4)] at hb
  exact (ha.trans_lt hs).not_ge hb

theorem triple_914 (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 4074≤q) (hn : 1480479000≤q*r)
    (he : ¬Decrease (2*(3*q*r))) (hv : mult 2 (3*q*r)=2) :
    2^914*common 3 q r < cost 3 q r :=
  lift_nine hq hr hq₀ hn (by decide : 1<4934930) he hv ((by decide : (2*2^914)^4 ≤ 2^3663).trans large_nine.le)

theorem triple_219 (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 4074≤q) (hn : 75000000≤q*r)
    (he : ¬Decrease (2*(3*q*r))) (hv : mult 2 (3*q*r)=2) :
    2^219*common 3 q r < cost 3 q r :=
  lift_nine hq hr hq₀ hn (by decide : 1<250000) he hv ((by decide : (2*2^219)^4 ≤ 2^882).trans middle_nine.le)

theorem triple_96 (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 4074≤q) (hn : 15000000≤q*r)
    (he : ¬Decrease (2*(3*q*r))) (hv : mult 2 (3*q*r)=2) :
    2^96*common 3 q r < cost 3 q r :=
  lift_nine hq hr hq₀ hn (by decide : 1<50000) he hv ((by decide : (2*2^96)^4 ≤ 2^390).trans small_nine.le)

end A211384Short.Mid
#print axioms A211384Short.Mid.large_nine
#print axioms A211384Short.Mid.triple_914
#print axioms A211384Short.Mid.triple_219
#print axioms A211384Short.Mid.triple_96
