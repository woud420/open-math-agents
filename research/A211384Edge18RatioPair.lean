import A211384Edge18BaseRange

/-!
# An alternative two-prime descent test without a cofactor cutoff
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem ratio_bound (_hx : 0<x) (hy : 0<y) (ho : y≤x) (hu : x≤2*d)
    (hs : 600≤y ∨ 16000≤x) (he : ¬Earlier (2*d))
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^12*u^5 ≤ (2*p)^12*v^5 := by
  have h₀ := interval_power hy ho hu hs he
  have h₁ := Nat.mul_le_mul_left (p^12*u^5) h₀
  have h₂ : (q^12*u^5)*(y^12*a y^5) ≤ ((2*p)^12*v^5)*(y^12*a y^5) := by
    calc
      _ = (q*y)^12*(u*a y)^5 := by ring
      _ = (p^12*u^5)*(x^12*a y^5) := by rw [←hxy];ring
      _ ≤ _ := h₁
      _ = (2*p)^12*y^12*(u*a x)^5 := by ring
      _ = _ := by rw [h];ring
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.mul_pos (pow_pos hy 12) (pow_pos (pos _ hy) 5))

theorem ratio_double (hx : 0<x) (hy : 0<y) (ho : y≤x) (hu : x≤d)
    (hs : 300≤y ∨ 8000≤x) (he : ¬Earlier (2*d))
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^12*(u*mult 2 y)^5 ≤ (2*p)^12*(v*mult 2 x)^5 := by
  apply ratio_bound (x:=2*x) (y:=2*y) (by omega) (by omega)
    (by omega) (by omega) (by omega) he
  · rw [mul_left_comm p,mul_left_comm q,hxy]
  rw [mult_eq 2 x,mult_eq 2 y]
  calc
    _ = mult 2 x * mult 2 y * (u*a x) := by ring
    _ = _ := by rw [h];ring


theorem pair_size (hd : 2500000<d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) : 300≤d/q ∨ 8000≤d/p := by
  obtain ⟨hp₁,hp₂,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq₁,hq₂,_⟩ := Nat.mem_primeFactors.mp hq
  have hd₁ := ((Nat.coprime_primes hp₁ hq₁).mpr ho.ne).mul_dvd_of_dvd_of_dvd hp₂ hq₂
  have hp₃ := Nat.le_of_dvd (row_pos hp) ((Nat.dvd_div_iff_mul_dvd hp₂).mpr hd₁)
  have hx := Nat.mul_div_cancel' hq₂
  by_contra! hh
  have := Nat.mul_le_mul (show q≤8000 by omega) (show d/q≤300 by omega)
  omega


end A211384Edge18
#print axioms A211384Edge18.ratio_bound
#print axioms A211384Edge18.ratio_double
#print axioms A211384Edge18.pair_size
