import A211384Dual18Floor
import A211384Edge18Verified

/-!
# A power bound before the first quotient below four

Growth by 28 at ratio 18/5 suffices for exponent 13/5.
The growth margin covers rounding beyond index 1700,
and an earlier finite estimate handles the initial range. For the base interval we use a prime
between m and 4m/3 where the earlier doubling quotient is
a multiple of three and at least four.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {z : ℕ}

private theorem rounded (hk : 1700≤k) (hn : 5*n<18*(k+1)) :
    n^13 ≤ 28^5*k^13 := by
  have h : 500*n ≤ 1801*k := by omega
  have h₁ := Nat.pow_le_pow_left h 13
  rw [mul_pow,mul_pow] at h₁
  have h₂ := Nat.mul_le_mul_right (k^13) (by decide : 1801^13 ≤ 500^13*28^5)
  rw [mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)

theorem short_six (hl : FirstLow d) (hm : 600≤ m) (hu : n ≤ 2*d) (hx : 8*m≤3*n) :
    6*a m ≤ a n := by
  by_cases h : m<2250000
  · have h₁ := initial_forty (by omega : 155≤ m) (by omega)
    exact le_trans (by omega : 6*a m≤a (2*m)) (increasing.monotone (by omega))
  obtain ⟨s,t,u,hp,_,_,hs,ht,hu',ht'⟩ := A211384EdgeBertrand.three (by omega : 2250000≤ m)
  have h₁ := prime_multiple hp (by omega)
  have h₂ := before_low hl (by omega : 8≤ s) (by omega)
  have h₃ := Nat.mul_le_mul_right (a s) (by omega : 6 ≤ mult 2 s)
  rw [←mult_eq] at h₃
  exact (Nat.mul_le_mul_left _ (increasing.monotone hs.le)).trans
    (h₃.trans (increasing.monotone (by omega)))

private theorem ratio_start {c t : ℕ} (hn : 10*n≤c*m) (hg : t*a m ≤ a n)
    (ht : c^13≤20^13*t^5) :
    n^13*a m^5≤(2*m)^13*a n^5 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<10^13)
  calc
    _ = (10*n)^13*a m^5 := by rw [mul_pow,mul_assoc]
    _ ≤ (c*m)^13*a m^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = (c^13*(m^13*a m^5)) := by rw [mul_pow,mul_assoc]
    _ ≤ (20^13*t^5)*(m^13*a m^5) := Nat.mul_le_mul_right _ ht
    _ = 10^13*((2*m)^13*(t*a m)^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))

theorem first_power (hl : FirstLow d) (hm : 600≤ m) (h₀ : m≤n) (hu : n≤2*d) :
    n^13*a m^5 ≤ (2*m)^13*a n^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : 18*m≤5*n
    · let k := 5*n/18
      have hk : m≤k := by unfold k;omega
      have hk' : k<n := by unfold k;omega
      obtain ⟨t,ht,h₁⟩ : ∃ t, n^13≤t^5*k^13 ∧ t*a k≤a n := by
        by_cases h : 1700≤k
        · exact ⟨28,rounded h (by unfold k;omega),
            (A211384Edge18.short_growth (hm.trans hk) (by unfold k;omega : 18*k≤5*n) hl hu).le⟩
        have h₂ := A211384Universal.Budget.effective (hm.trans hk) (by omega)
          (by unfold k;omega : 10*k≤3*n+6)
        have h₃ := Nat.pow_le_pow_left (show n≤4*k by unfold k;omega) 13
        rw [mul_pow] at h₃
        exact ⟨292,h₃.trans (Nat.mul_le_mul_right _ (by decide)),by omega⟩
      have h₂ := ih k hk' hk (by omega)
      calc
        _ ≤ (t^5*k^13)*a m^5 := Nat.mul_le_mul_right _ ht
        _ = t^5*(k^13*a m^5) := by rw [mul_assoc]
        _ ≤ t^5*((2*m)^13*a k^5) := Nat.mul_le_mul_left _ h₂
        _ = (2*m)^13*(t*a k)^5 := by rw [mul_pow t,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    by_cases hn : 8*m≤3*n
    · exact ratio_start (by omega : 10*n≤36*m) (short_six hl hm hu hn) (by decide)
    by_cases hn' : 2*m<n
    · have hw := Nat.mul_le_mul_right (a m) (before_low hl (by omega : 8≤ m) (by omega))
      rw [←mult_eq] at hw
      exact ratio_start (by omega : 10*n≤27*m) (hw.trans (increasing.monotone hn'.le)) (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (increasing.monotone h₀) _)

end A211384Dual18
#print axioms A211384Dual18.first_power
