import A211384OddTripleWide

/-!
# Overlap of two intervals for small odd primes
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

structure Row (p q r : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  op : ¬2∣p
  oq : ¬2∣q
  or' : ¬2∣r
  hv : mult 2 (p*q*r)=2
  hw : 2 < mult 2 (p*q*r-1)
  he : ¬Below (2*(p*q*r)) r

def Line (p q r l m : ℕ) : Prop :=
  shared p q r*a (m*r) ≤ 4*part p q r*a (l*r)

def Loss (p q r : ℕ) : Prop :=
  ∃ k, p≤k ∧ k≤q ∧ shared p q r^2*a ((2*k+1)*r) ≤ (4*part p q r)^2*a (k*r)

theorem Row.swap (h : Row p q r) : Row q p r := by
  refine ⟨h.hq,h.hp,h.hr,h.oq,h.op,h.or',?_,?_,?_⟩ <;> rw [mul_comm q p]
  · exact h.hv
  · exact h.hw
  exact h.he

theorem Line.flip (h : Line p q r l m) : Line q p r l m := by
  unfold Line
  rw [show shared q p r = shared p q r by unfold shared;rw [Nat.gcd_comm],
      show part q p r = part p q r by unfold part; rw [mul_comm q p,Nat.lcm_comm]]
  exact h

theorem Line.overlap (h : Line p q r l m) (h' : Line p q r x y)
    (hl : p≤l) (hl' : l≤q) (hx : x≤ m) (hy : 2*l<y) :
    Loss p q r := by
  refine ⟨l,hl,hl',?_⟩
  calc
    _ ≤ shared p q r^2*a (y*r) :=
      Nat.mul_le_mul_left _ (increasing.monotone (Nat.mul_le_mul_right r hy))
    _ = shared p q r*(shared p q r*a (y*r)) := by ring
    _ ≤ shared p q r*(4*part p q r*a (x*r)) := Nat.mul_le_mul_left _ h'
    _ ≤ shared p q r*(4*part p q r*a (m*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (increasing.monotone (Nat.mul_le_mul_right r hx)))
    _ = 4*part p q r*(shared p q r*a (m*r)) := by ring
    _ ≤ 4*part p q r*(4*part p q r*a (l*r)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem Row.interval (h : Row p q r)
    (l x y : ℕ) (hl : ¬2∣l) (hx : ¬2∣x) (hy : ¬2∣y)
    (ho : ¬p∣l) (hc : x.Coprime y)
    (h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) :
    Line p q r (p*l) (x*l) := by
  apply odd_interval h.hp h.hq h.hr h.hv h.hw h.op h.or' (by omega) (by omega)
    (by omega) hl hx hy ho _ h₀ h₁ h₂ h.he
  intro t ht htx hty
  have h' := Nat.dvd_gcd htx hty
  exact ht.not_dvd_one (hc ▸ h' : t ∣ 1)

theorem Row.direct (h : Row p q r) (m : ℕ)
    (hm : ¬2∣m) (hd : ¬p∣m) (hl : m<2*q) :
    Line p q r q m := by
  exact (step h.hp h.hq h.hr h.hv h.hw (by omega : 0< m) hl
    (fun ht => h.he ((ht.to_odd h.or' hm hd).below h.hp h.hq h.op h.oq))).le

theorem Row.direct' (h : Row p q r) (hl : 3≤p) (hm : 3≤q) :
    Line p q r q (2*q-3) := by
  by_cases hd : p∣2*q-3
  · have hd' : ¬p∣2*q-1 := by
      intro h'
      have hh := Nat.dvd_sub h' hd
      rw [show 2*q-1-(2*q-3)=2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    exact (Nat.mul_le_mul_left (shared p q r)
      (increasing.monotone (Nat.mul_le_mul_right r (show 2*q-3≤2*q-1 by omega)))).trans
      (h.direct (2*q-1) (by omega) hd' (by omega))
  exact h.direct _ (by omega) hd (by omega)

theorem Row.fixed (h : Row p q r) (hl : 3≤p) (hm : p<q)
    (l x y : ℕ) (ol : ¬2∣l) (ox : ¬2∣x) (oy : ¬2∣y)
    (ho : ¬p∣l) (hc : x.Coprime y)
    (h₀ : p*l≤2*q-3) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) (h₃ : 2*q<x*l) :
    Loss p q r :=
  (h.direct' hl (by omega)).overlap
    (h.interval l x y ol ox oy ho hc
      ((show p*l<2*q by omega).trans_le (by nlinarith)) h₁ h₂)
    hm.le le_rfl h₀ h₃

end A211384OddTriple
#print axioms A211384OddTriple.Row.fixed
#print axioms A211384OddTriple.Line.overlap
