import A211384WidePrimeCharge

/-!
# Simple-prime mass on a positive proportion of all final terms

The elementary binomial count and the abc bound apply simultaneously.
At any endpoint A=X^e with W≤X^D and e≥5D+7, at least
(1/2−ε)p distinct large primes q each have a unique multiple qt
among the last p indices. More than half the logarithmic height of
A is supplied separately at qt by simple primes missing all divisors
through p. They enter at qj with j dividing t.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

theorem prime_budget (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ e D : ℕ, 5*D+7≤e →
      a (p^2)=a p^e → window p≤a p^D →
        (1/2-ε)*(p:ℝ)≤#(bigPrimes p) ∧
        ∀ q∈bigPrimes p, p<q ∧ q.Prime ∧
          ∃ t : ℕ, 0<t ∧ t<p ∧ p*(p-1)≤q*t ∧ q*t<p^2 ∧
            a (p^2)<lateCharge (q*t) p ^ 2 ∧
            lateCharge (q*t) p ∣ ∏ j∈t.divisors,
              mass (round (q*j)) (before (q*t) (q*j)) 1 := by
  filter_upwards [eventually_ge_atTop 5,big_prime_many ε hε,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (heightThreshold (1/1000):ℝ))]
    with p hp hm ht e D he ha hw
  refine ⟨hm,fun q hq => ?_⟩
  obtain ⟨hq₀,hq',t,ht₀,ht',hl,hu⟩ := big_prime_witness (by omega) hq
  refine ⟨hq₀,hq',t,ht₀,ht',hl,hu,?_,prime_origin hq' (by omega) ht₀ ht'⟩
  have hx : 1<a p := lt_of_lt_of_le (by omega : 1<p) (increasing.id_le _)
  have h₀ := lpos hx
  have h₁ : (5:ℝ)*D+7≤e := by exact_mod_cast he
  change (heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₂ : (heightThreshold (1/1000):ℝ) ≤ L (a (p^2))-L (a p^D) := by
    rw [ha,lpow,lpow,←sub_mul]
    exact ht.trans (le_mul_of_one_le_left h₀.le (by linarith [Nat.cast_nonneg (α:=ℝ) D]))
  have h₃ := increasing.monotone hl
  unfold window at hw
  have h₄ := prime_log (by norm_num : (0:ℝ)<1/1000) (by norm_num) h₂ hq₀ hq' ht₀
    (increasing hu) (by omega)
  rw [ha,rad_pow _ (by omega),lpow,lpow] at h₄
  by_contra! h
  have h₅ := lmono (pow_pos (late_pos ..) _) h
  rw [ha,lpow,lpow] at h₅
  norm_num at h₅
  have h₆ : (0:ℝ)≤D := by positivity
  linarith only [h₄,h₅,h₀,lmono (pos _ ht₀) (increasing ht').le,rad_le (show 0<a p by omega),
    mul_le_mul_of_nonneg_right h₁ h₀.le,mul_nonneg h₆ h₀.le]

#print axioms prime_budget
end A211384Wide
