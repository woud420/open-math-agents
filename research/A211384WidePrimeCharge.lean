import A211384WideLateSquare
import A211384WidePrimePopulation

/-!
# Every large prime index divisor forces a large simple-prime contribution

For q>p prime and n=qt<p², every divisor of n not divisible by q
divides t. Hence the cost of removing their primes is bounded
by a(t)<a(p), rather than the total cost of all small divisors.
Every remaining simple prime must originate at qj for j dividing t.
-/

namespace A211384Wide
open A211384ABC A211384Research Finset Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

variable {p q t A W : ℕ}

theorem small_inherit (hq : p<q) (hq' : q.Prime) :
    mass (a (q*t)) 1 1 ∣ a t * lateCharge (q*t) p := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨hp,hd,_,hk⟩ := A211384LowMass.mem (by decide : 0<1) hr
  by_cases he : r∣earlyCost (q*t) p
  · obtain ⟨d,hd',h₀⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff a).mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd'
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    have h₅ : ¬q∣d := fun h => hq.not_ge ((Nat.le_of_dvd h₃ h).trans h₄)
    have h₆ := (hq'.coprime_iff_not_dvd.mpr h₅).symm.dvd_of_dvd_mul_left h₂
    exact dvd_mul_of_dvd_left (h₀.trans (term_dvd h₆)) _
  have ht : 0<a (q*t) := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp
    (mem_sdiff.mp (mem_filter.mp hr).1).1).2.2
  exact dvd_mul_of_dvd_right (A211384LowMass.inherit ht dvd_rfl hp hd he hk) _

theorem prime_origin (hq' : q.Prime) (_hp : 2≤p) (ht : 0<t) (ht' : t<p) :
    lateCharge (q*t) p ∣ ∏ j∈t.divisors,
      mass (round (q*j)) (before (q*t) (q*j)) 1 := by
  apply A211384LowMass.mass_dvd
  intro r hr
  have hn := Nat.mul_pos hq'.pos ht
  obtain ⟨hpr,hd,he,hk⟩ := A211384LowMass.mem (early_pos (q*t) p) hr
  obtain ⟨d,hd',h₀,h₁,h₂⟩ := least_source hpr hn hd
  have h₃ := (Nat.mem_divisors.mp hd').1
  have h₄ : p<d := by
    by_contra! h'
    apply he
    refine h₀.trans (dvd_prod_of_mem a (show d∈early (q*t) p from ?_))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h₃ hn,h'⟩,h₃⟩
  obtain ⟨j,rfl⟩ : q∣d := by
    by_contra h'
    have h₅ := (hq'.coprime_iff_not_dvd.mpr h').symm.dvd_of_dvd_mul_left h₃
    exact h₄.not_ge ((Nat.le_of_dvd ht h₅).trans ht'.le)
  have hj := Nat.dvd_of_mul_dvd_mul_left hq'.pos h₃
  have h₅ := (A211384LowMass.round_dvd (show 3≤q*j by omega)).trans (term_dvd h₃)
  have h₆ : r∣mass (round (q*j)) (before (q*t) (q*j)) 1 :=
    A211384LowMass.inherit (pos _ hn) h₅ hpr (h₂ (by omega)) h₁ hk
  exact h₆.trans (dvd_prod_of_mem (fun j => mass (round (q*j)) (before (q*t) (q*j)) 1)
    (Nat.mem_divisors.mpr ⟨hj,ht.ne'⟩))

theorem prime_log {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    (hA : (heightThreshold η:ℝ)≤L A-L W)
    (hq : p<q) (hq' : q.Prime) (ht : 0<t)
    (h₀ : a (q*t)<A) (h₁ : A≤a (q*t)+W) :
    (1-2*η)*L A-2*L (radical A)-2*L W ≤
    L (a t)+L (lateCharge (q*t) p) := by
  have h₂ := pos _ (Nat.mul_pos hq'.pos ht)
  have h₃ := lmono (by omega : 0<A-a (q*t)) (show A-a (q*t)≤W by omega)
  have h₄ := difference hη hη' h₂ (by omega : 0<A-a (q*t))
    (show a (q*t)+(A-a (q*t))=A by omega) (by linarith)
  have h₅ := lmono (mass_pos ..) (Nat.le_of_dvd (Nat.mul_pos (pos _ ht) (late_pos ..))
    (small_inherit hq hq'))
  rw [lmul (pos _ ht) (late_pos ..)] at h₅
  linarith only [h₃,h₄,h₅,simple_log h₂,lmono h₂ h₀.le]

#print axioms prime_log
#print axioms prime_origin
end A211384Wide
