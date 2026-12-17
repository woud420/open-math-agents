import A211384Dual18Power

/-!
# A fifth-row bound needing only the first low index

A steady prime with residue two modulo three cannot have
fourth quotient thirty. Smaller fourth quotients are excluded by
short interval growth, and the fifth quotient is a multiple of seven.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem fourth36 (hl : FirstLow d) (g : Grid t 4) (hr : t%3=2)
    (hu : 4*t<2*d) : 36≤ mult 4 t := by
  have ht : 600≤t := (by decide : 600 ≤ 2^128).trans g.1
  have hf := A211384Edge18.short_growth ht (by omega : 18*t≤5*(4*t)) hl hu.le
  rw [mult_eq 4 t] at hf
  have hw := Nat.lt_of_mul_lt_mul_right hf
  have hh := g.dvd (by decide)
  rw [show a 4=6 by decide] at hh
  have hx := prime_multiple g.2.1 (by omega)
  have hy := before_low hl (by omega : 8≤t) (by omega)
  have hz := Nat.mul_le_mul_right (a (2*t)) (before_low hl (by omega : 8≤2*t) (by omega))
  rw [←mult_eq,show 2*(2*t)=4*t by omega,mult_eq 4 t,mult_eq 2 t,←mul_assoc] at hz
  have hk := Nat.le_of_mul_le_mul_right hz (pos _ g.2.1.pos)
  by_contra! hv
  exact A211384Edge18.no_thirty g hr (by omega) (by omega)

theorem sixfold42 (hl : FirstLow d) (hm : 600≤ m) (hn : 50*m≤9*n) (hu : n≤2*d) :
    42*a m < a n := by
  by_contra! hx
  have h₀ : 2^128≤ m := by
    by_contra! h
    have := A211384Universal.Budget.effective hm h.le (by omega : 10*m≤3*n+6)
    omega
  obtain ⟨t,hp,hr,ht,hy,hz⟩ := A211384AP.MidAP.sample (m:=m) (n:=n) (d:=5) (H:=42)
    (by decide) (by decide) ((by decide : 2^127≤2^128).trans h₀) (by omega) hx
  have g : Grid t 5 := ⟨h₀.trans ht.le,hp,hz⟩
  have h₁ := fourth36 hl (g.short (by decide)) hr (by omega)
  have h₂ := g.dvd (by decide)
  rw [show a 5=7 by decide] at h₂
  have h₃ := g.lt (by decide : 4<5)
  have h₄ := Nat.mul_le_mul_right (a t) (show 42≤ mult 5 t by omega)
  rw [←mult_eq] at h₄
  have h₅ := increasing ht
  have h₆ := increasing hy
  omega

end A211384Dual18
#print axioms A211384Dual18.sixfold42
