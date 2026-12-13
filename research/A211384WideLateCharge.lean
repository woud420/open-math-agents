import A211384WideEarlyCount
import A211384WideJointOrigin

/-!
# Simple prime factors supplied only at large divisors

Remove, separately at each term, primes inherited from divisors
through p. A remaining prime of multiplicity one comes from a
rounding multiplier at a divisor greater than p. No such divisor
has two multiples in a p-term interval.
-/

namespace A211384Wide
open A211384ABC A211384Research Finset Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

variable {n b p : ℕ}

def lateCharge (n p : ℕ) := mass (a n) (earlyCost n p) 1

theorem early_pos (n p : ℕ) : 0<earlyCost n p :=
  prod_pos fun _ hd => pos _ (mem_Ioc.mp (mem_filter.mp hd).1).1

theorem late_pos (n p : ℕ) : 0<lateCharge n p := mass_pos ..

theorem early_late (n p : ℕ) :
    mass (a n) 1 1 ∣ earlyCost n p * lateCharge n p := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨hp,hd,_,hk⟩ := A211384LowMass.mem (by decide : 0<1) hr
  by_cases he : r∣earlyCost n p
  · exact dvd_mul_of_dvd_left he _
  have ht : 0<a n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp
    (mem_sdiff.mp (mem_filter.mp hr).1).1).2.2
  exact dvd_mul_of_dvd_right (A211384LowMass.inherit ht dvd_rfl hp hd he hk) _

theorem late_origin (hn : 0<n) (hp : 2≤p) :
    lateCharge n p ∣ ∏ d∈n.divisors.filter (p<·), mass (round d) (before n d) 1 := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨hpr,hd,he,hk⟩ := A211384LowMass.mem (early_pos n p) hr
  obtain ⟨d,hd',h₀,h₁,h₂⟩ := least_source hpr hn hd
  have h₃ := (Nat.mem_divisors.mp hd').1
  have h₄ : p<d := by
    by_contra! h'
    apply he
    refine h₀.trans (dvd_prod_of_mem a (show d∈early n p from ?_))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h₃ hn,h'⟩,h₃⟩
  have h₅ := (A211384LowMass.round_dvd (show 3≤d by omega)).trans (term_dvd h₃)
  have h₆ : r∣mass (round d) (before n d) 1 :=
    A211384LowMass.inherit (pos _ hn) h₅ hpr (h₂ (by omega)) h₁ hk
  exact h₆.trans (dvd_prod_of_mem (fun d => mass (round d) (before n d) 1)
    (mem_filter.mpr ⟨hd',h₄⟩))

theorem late_log {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    {A W : ℕ} (ht : (heightThreshold η:ℝ)≤L A-L W)
    (hn : 0<n) (h₀ : a n<A) (h₁ : A≤a n+W) :
    (1-2*η)*L A-2*L (radical A)-2*L W ≤
    L (earlyCost n p)+L (lateCharge n p) := by
  have h₂ := pos n hn
  have h₃ := lmono (by omega : 0<A-a n) (show A-a n≤W by omega)
  have h₄ := difference hη hη' h₂ (by omega : 0<A-a n) (show a n+(A-a n)=A by omega)
    (by linarith)
  have h₅ := lmono (mass_pos ..) (Nat.le_of_dvd (Nat.mul_pos (early_pos n p) (late_pos n p))
    (early_late n p))
  rw [lmul (early_pos n p) (late_pos n p)] at h₅
  linarith only [h₃,h₄,h₅,simple_log h₂,lmono h₂ h₀.le]

theorem log_prod_charge (s : Finset ℕ) (p : ℕ) :
    L (∏ n∈s, lateCharge n p)=∑ n∈s,L (lateCharge n p) := by
  induction s using Finset.induction_on with
  | empty => simp [L]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,lmul (late_pos i p) (prod_pos (fun _ _ => late_pos ..)),ih]

def lateTotal (b p : ℕ) := ∏ n∈Ico b (b+p), lateCharge n p

theorem late_charge {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    {A W : ℕ} (hb : 0<b) (hp : 1≤p)
    (ht : (heightThreshold η:ℝ)≤L A-L W)
    (h : ∀ n∈Ico b (b+p), a n<A ∧ A≤a n+W) :
    p*((1-2*η)*L A-2*L (radical A)-2*L W-(2+Real.log p)*L (a p)) ≤
    L (lateTotal b p) := by
  have h₀ (n : ℕ) (hn : n∈Ico b (b+p)) := late_log (p:=p) hη hη' ht
    (hb.trans_le (mem_Ico.mp hn).1) (h n hn).1 (h n hn).2
  have h₁ := sum_le_sum h₀
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,sum_add_distrib,
    ←log_prod_charge] at h₁
  unfold lateTotal
  linarith only [h₁,log_early hb hp]

#print axioms late_origin
#print axioms late_charge
end A211384Wide
