import A211384Bit19Unique
import A211384Reflect19Small49
import A211384Bit19Count

/-!
# Classification of the two tests for all prime pairs
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem four_of_sweep (h : Sweep) : Four := by
  intro m hm
  rcases le_total m (2^128) with hh|hh
  · have := forty_three hm hh
    have := pos m (by omega)
    omega
  exact A211384Reflect19.fourth32 hh (supply h hh (by decide))

theorem stronger (hw : Four) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) :
    let A := mult p (d/p)*mult 2 (d/q)
    let D := mult q (d/q)*mult 2 (d/p)
    q^49*A^20 ≤ (2*p)^49*D^20 := by
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  obtain ⟨hp',hp₁,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq₁,_⟩ := Nat.mem_primeFactors.mp hq
  have h₂ := ((Nat.coprime_primes hp' hq').mpr ho.ne).mul_dvd_of_dvd_of_dvd hp₁ hq₁
  rw [mul_comm] at h₂
  have h₃ := Nat.le_of_dvd (row_pos hq) ((Nat.dvd_div_iff_mul_dvd hq₁).mpr h₂)
  exact A211384Reflect19.all_49_double hw (row_pos hp) (row_pos hq)
    (Nat.div_le_div_left ho.le hp'.pos) (.inl (hp'.two_le.trans h₃)) (h₀.trans h₁.symm) hh

theorem weaken (hp : p<q) (hu : u≤v) (hh : q^49*u^20 ≤ (2*p)^49*v^20) :
    q^12*u^5 ≤ (2*p)^12*v^5 := by
  rcases le_total q (2*p) with h|h
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left hu _)
  have he : (q^12*u^5)^4≤((2*p)^12*v^5)^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
    calc
      _ = q^49*u^20 := by ring
      _ ≤ (2*p)^49*v^20 := hh
      _ = 2*p*((2*p)^12*v^5)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  by_contra! hlt
  exact he.not_gt (Nat.pow_lt_pow_left hlt (by decide))

theorem first_never (hw : Four) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) :
    let A := mult p (d/p)*mult 2 (d/q)
    let D := mult q (d/q)*mult 2 (d/p)
    q^12*A^5 ≤ (2*p)^12*D^5 := by
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  have hx : d/q≤d/p := Nat.div_le_div_left ho.le (Nat.prime_of_mem_primeFactors hp).pos
  apply weaken ho _ (stronger hw hp hq ho)
  apply Nat.le_of_mul_le_mul_right _ (pos _ (row_pos hq))
  calc
    _ = mult p (d/p)*a (2*(d/q)) := by rw [mul_assoc,←mult_eq]
    _ ≤ mult p (d/p)*a (2*(d/p)) := Nat.mul_le_mul_left _ (increasing.monotone (by omega))
    _ = mult 2 (d/p)*(mult p (d/p)*a (d/p)) := by rw [mult_eq 2,mul_left_comm]
    _ = _ := by rw [hh];ring

theorem classify (hw : Four) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) : Fires d p q ↔ d=39 ∧ p=3 ∧ q=13 := by
  constructor
  · rintro (h|⟨i,hi,hu,hb⟩)
    · exact (h.not_ge (first_never hw hp hq ho)).elim
    exact only_pair hp hq hi hu hw hb
  rintro ⟨rfl,rfl,rfl⟩
  exact fires39

end A211384Bit19
#print axioms A211384Bit19.four_of_sweep
#print axioms A211384Bit19.stronger
#print axioms A211384Bit19.first_never
#print axioms A211384Bit19.classify
