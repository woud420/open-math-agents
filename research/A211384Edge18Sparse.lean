import A211384Edge18Close

/-!
# Separation for divisors of each prime deletion and for the remaining primes
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem spaced (hf : Failure 2 8 4 d) (hb : ¬BinaryLoss (2*d))
    (hx : 96008≤x) (hz : z≤d) (hu : mult 2 z * mult 2 x ≤324) :
    z≤x+24002 ∨ 2*x<z := by
  have hs := wide_seed (by decide : 12000 ≤ 12001) (by decide)
  by_contra! hh
  obtain ⟨y,hy,hy',h₁,h₂⟩ := odd_between (k:=12001) (by decide) (by omega) hh.1
  have h₃ := binary_bound (by decide : 1<12001) (by omega : 1<y) (by decide) hy'
    (h₂.trans_le hz) hb
  have h₄ := bracket h₁.le h₂ hh.2
  have hm := Nat.le_mul_of_pos_left y (by decide : 0<12001)
  have h₅ := hf.prior y hy (by omega)
  have h₆ := Nat.mul_le_mul hs h₅
  omega

theorem all_rows (hd : Bounded d) (hv : mult 2 d=2) (hx : 1<x) (hx' : x∣d) :
    mult 2 x≤18 := by
  have hn := hd.prior.start
  rcases (Nat.le_of_dvd (by omega : 0<d) hx').eq_or_lt with e|e
  · subst x;omega
  exact hd.upper hx hx' e

theorem shared (hd : Bounded d) (hv : mult 2 d=2)
    (hk : 96008≤k) (hx : 0<x) (hx' : k*x∣d) (hz' : k*z∣d) (hxz : x<z) :
    2*x<z := by
  have hn := hd.prior.start
  have hy := Nat.le_mul_of_pos_right k hx
  have hy' := Nat.mul_le_mul_left k (show x+1≤z by omega)
  rw [mul_add,mul_one] at hy'
  have h₁ := all_rows hd hv (by omega) hx'
  have h₂ := all_rows hd hv (by omega) hz'
  have h₃ := Nat.le_of_dvd (by omega : 0<d) hz'
  have h₄ := spaced hd.prior hd.earlier (hk.trans hy) h₃ (Nat.mul_le_mul h₂ h₁)
  have h₅ : 2*(k*x)<k*z := by omega
  rw [mul_left_comm] at h₅
  exact Nat.lt_of_mul_lt_mul_left h₅

theorem after_deletion (hd : Bounded d) (hv : mult 2 d=2)
    (hk : 2500000<k) (hk' : k∣d) (hx : 0<x) (hx' : x∣d/k) (hz' : z∣d/k)
    (hxz : x<z) : 2*x<z :=
  shared hd hv (by omega : 96008≤k) hx ((Nat.dvd_div_iff_mul_dvd hk').mp hx')
    ((Nat.dvd_div_iff_mul_dvd hk').mp hz') hxz

theorem two_primes (hd : Bounded d) (hv : mult 2 d=2)
    (hp : p.Prime) (_hq : q.Prime) (hpq : p<q) (hu : q≤2*p) (hh : p*q∣d) :
    d/(p*q)≤59 := by
  have h₀ := Nat.div_dvd_of_dvd hh
  by_contra! h
  have hl : 2500000<d/(p*q) := lt_of_not_ge fun hle => h.not_ge (hd.gap h₀ hle)
  have h₁ := Nat.mul_div_cancel' hh
  rw [mul_comm] at h₁
  have h₂ : d/(p*q)*p∣d := (Nat.mul_dvd_mul_left (d/(p*q)) (dvd_mul_right p q)).trans (dvd_of_eq h₁)
  have h₃ : d/(p*q)*q∣d := (Nat.mul_dvd_mul_left (d/(p*q)) (dvd_mul_left q p)).trans (dvd_of_eq h₁)
  exact hu.not_gt (shared hd hv (by omega) hp.pos h₂ h₃ hpq)

end A211384Edge18
#print axioms A211384Edge18.spaced
#print axioms A211384Edge18.all_rows
#print axioms A211384Edge18.shared
#print axioms A211384Edge18.after_deletion
#print axioms A211384Edge18.two_primes
