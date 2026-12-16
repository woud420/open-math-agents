import A211384MidTwoRows

/-!
# A quadrupling lower bound from seven divisors
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 2000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private def block (t : ℕ) : List ℕ → ℕ
  | [] => readTerm t
  | x::xs => (readTerm x).lcm (block t xs)

private theorem block_dvd {t : ℕ} (ht : 0<t) (hu : t≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣4*t)
    (hb : 0<block t xs) : block t xs ∣ a (4*t) := by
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
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣4*x)
    (hb : 2^B*readTerm x<block x xs) : 2^B < mult 4 x := by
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

set_option maxHeartbeats 90000000 in
theorem large_four : 2^1911 < mult 4 4849845 :=
  beyond (xs:=[3879876,2771340,1763580,1492260,1141140,1021020])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem four_eq (hx : 0<x) : mult 2 x * mult 2 (2*x) = mult 4 x := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
  rw [mul_comm (mult 2 x),mul_assoc,←mult_eq,←mult_eq,←mult_eq,←mul_assoc]
  rfl

theorem small_four : 2^441 < mult 4 250000 :=
  beyond (xs:=[1000000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem floor_transfer (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 164≤q) (hn : 220*x≤q*r) (hx : 1<x)
    (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2)
    (h : (2*B)^3 ≤ mult 4 x) :
    B*common 2 q r < cost 2 q r := by
  have hs := even_rows hq hr hq₀ he hv hx (show 1<2*x by omega) (by omega)
  rw [four_eq (by omega)] at hs
  have ha := Nat.mul_le_mul_left (common 2 q r^3) h
  by_contra! hc
  have hb := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) 3
  rw [←mul_assoc 2 B,mul_pow (2*B),mul_comm ((2*B)^3)] at hb
  exact (ha.trans_lt hs).not_ge hb

theorem even_636 (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 164≤q) (hn : 1066965900≤q*r)
    (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2) :
    2^636*common 2 q r < cost 2 q r :=
  floor_transfer hq hr hq₀ hn (by decide : 1<4849845) he hv large_four.le

theorem even_146 (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 164≤q) (hn : 55000000≤q*r)
    (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2) :
    2^146*common 2 q r < cost 2 q r :=
  floor_transfer hq hr hq₀ hn (by decide : 1<250000) he hv small_four.le

end A211384Short.Mid
#print axioms A211384Short.Mid.even_146
#print axioms A211384Short.Mid.large_four
#print axioms A211384Short.Mid.even_636
