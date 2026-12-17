import A211384Dual18Ninety

/-!
# A power estimate for the entire interval before a counterexample

The fourfold estimate holds even after a small doubling quotient.
The interval below four uses the prime supply up to four thirds,
the universal tripling estimate, and the earlier computational bound.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


variable {N : ℕ}

theorem short_three (hm : 600≤ m) (hx : 8*m≤3*n) : 3*a m ≤ a n := by
  by_cases h : m<2250000
  · have h₁ := initial_forty (by omega : 155≤ m) (by omega)
    exact le_trans (by omega : 3*a m≤a (2*m)) (increasing.monotone (by omega))
  obtain ⟨s,t,u,hp,_,_,hs,ht,hu',ht'⟩ := A211384EdgeBertrand.three (by omega : 2250000≤ m)
  have h₁ := prime_multiple hp (by omega)
  have h₂ := mult_lower hp.pos 2
  have h₃ := Nat.mul_le_mul_right (a s) (by omega : 3 ≤ mult 2 s)
  rw [←mult_eq] at h₃
  exact (Nat.mul_le_mul_left _ (increasing.monotone hs.le)).trans
    (h₃.trans (increasing.monotone (by omega)))

private theorem power_start {c t : ℕ} (hn : 3*n≤c*m) (hg : t*a m ≤ a n)
    (ht : c^12≤6^12*t^5) :
    n^12*a m^5≤(2*m)^12*a n^5 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3^12)
  calc
    _ = (3*n)^12*a m^5 := by rw [mul_pow,mul_assoc]
    _ ≤ (c*m)^12*a m^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = (c^12*(m^12*a m^5)) := by rw [mul_pow,mul_assoc]
    _ ≤ (6^12*t^5)*(m^12*a m^5) := Nat.mul_le_mul_right _ ht
    _ = 3^12*((2*m)^12*(t*a m)^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))

theorem before_power (hm : 600≤ m) (h₀ : m≤n) (hu : n≤N) (he : ¬Earlier N) :
    n^12*a m^5 ≤ (2*m)^12*a n^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : 4*m≤n
    · let k := n/4
      have hk : m≤k := by unfold k;omega
      have hk' : k<n := by unfold k;omega
      have hk₁ : 4*k≤n := by unfold k;omega
      have hs := A211384Edge18.twenty_eight (m:=k) (by omega)
        (fun ⟨i,hi,hb⟩ => he ⟨i,hi.trans_le (hk₁.trans hu),hb⟩)
      have h₁ := hs.trans_le (increasing.monotone hk₁)
      have h₂ := ih k hk' hk (by omega)
      have h₃ := Nat.pow_le_pow_left (show 1000*n≤4005*k by unfold k;omega) 12
      rw [mul_pow,mul_pow] at h₃
      have h₄ := Nat.mul_le_mul_right (k^12) (by decide : 4005^12 ≤ 1000^12*28^5)
      rw [mul_assoc] at h₄
      have ht : n^12≤28^5*k^12 := Nat.le_of_mul_le_mul_left (h₃.trans h₄) (by positivity)
      calc
        _ ≤ (28^5*k^12)*a m^5 := Nat.mul_le_mul_right _ ht
        _ = 28^5*(k^12*a m^5) := by rw [mul_assoc]
        _ ≤ 28^5*((2*m)^12*a k^5) := Nat.mul_le_mul_left _ h₂
        _ = (2*m)^12*(28*a k)^5 := by rw [mul_pow 28,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁.le _)
    by_cases hn : 10*m≤3*n
    · have hw : 6*a m≤a n := by
        rcases le_total m (2^128) with hx|hx
        · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm hx (by omega)
          omega
        exact (A211384Short.Mid.double_tenth ((by decide : 2^127≤2^128).trans hx)
          (by omega) hu he).le
      exact power_start (by omega : 3*n≤12*m) hw (by decide)
    by_cases hn' : 3*m≤n
    · exact power_start (by omega : 3*n≤10*m)
        ((A211384Global.triple (by omega : 0< m)).trans (increasing.monotone hn')) (by decide)
    by_cases h₄ : 8*m≤3*n
    · exact power_start (by omega : 3*n≤9*m) (short_three hm h₄) (by decide)
    by_cases h₅ : 2*m≤n
    · exact power_start (by omega : 3*n≤8*m)
        ((double_le (by omega : 0< m)).trans (increasing.monotone h₅)) (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (increasing.monotone h₀) _)

end A211384Dual18
#print axioms A211384Dual18.before_power
