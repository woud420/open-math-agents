import A211384ShortFreeTen
import A211384ShortSevenDescent
import A211384TriPowers
import A211384TriNineFull
import A211384ProngTwice

/-!
# An obstruction at every even drop
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n m b r p q : ℕ}

theorem half_nine (hm : 4 ≤ m) (hv : mult 2 (2*m)=2) (he : ¬Earlier (4*m)) :
    9 ≤ mult 2 m := by
  have h := low_double (by omega) hv
  have h₀ := four_eighteen (by omega : 200 ≤ m) le_rfl he
  have h₁ := Nat.mul_le_mul_right (a m) h₀
  rw [←mult_eq,show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m] at h₁
  exact Nat.le_of_mul_le_mul_right (show 9*a m ≤ mult 2 m*a m by omega) (pos _ (by omega))

theorem half_modulus (hm : 4 ≤ m) (hv : mult 2 (2*m)=2)
    (hw : 2 < mult 2 (2*m-1)) (he : ¬Earlier (4*m)) :
    5*a m ≤ M (2*m) ∧ (a (2*m)=M (2*m) → 9*a m ≤ M (2*m)) := by
  have h := Nat.mul_le_mul_right (a m) (half_nine hm hv he)
  rw [←mult_eq] at h
  obtain ⟨b,hb⟩ : a m ∣ M (2*m) := by
    apply Finset.dvd_lcm
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left m 2,by omega⟩
  have hl : 9*a m ≤ 2*M (2*m) := by
    rcases (drop_two (by omega) hv hw).2.1 with h'|h' <;> omega
  rw [hb,mul_comm (a m),←mul_assoc] at hl
  have := Nat.le_of_mul_le_mul_right hl (pos m (by omega))
  exact ⟨by rw [hb,mul_comm (a m)];exact Nat.mul_le_mul_right _ (by omega),by omega⟩

theorem binary_cover (hc : CofactorCover m b) (hm : 4 ≤ m) (hb : 0<b)
    (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) (he : ¬Earlier (4*m)) :
    5 ≤ b ∧ (b ≤ 8 → a (2*m)=2*M (2*m) ∧ mult 2 (2*m-1)=3 ∧ mult 2 m=2*b) := by
  have ht := half_nine hm hv he
  rcases hc.ratio hm hv hw with ⟨ha,hd⟩|⟨ha,hw',_,_,hd⟩
  · have := Nat.le_of_dvd hb hd
    exact ⟨by omega,by omega⟩
  have := Nat.le_of_dvd (by omega) hd
  refine ⟨by omega,fun hh => ⟨ha,hw',?_⟩⟩
  obtain ⟨k,hk⟩ := hd
  by_contra! h
  have : 2 ≤ k := by
    by_contra! h'
    interval_cases k <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left (mult 2 m) this
  omega

theorem binary_descent (hq : q.Prime) (hr : r≤3) (hd : 8≤2*(2^r*q))
    (hv : mult 2 (2*(2^r*q))=2) (hw : 2 < mult 2 (2*(2^r*q)-1)) :
    Earlier (4*(2^r*q)) := by
  by_contra he
  have hc := cover_pow_prime hq r
  have hb : 0 < mult 2 (2^r) ∧ mult 2 (2^r) ≤ 4 := by interval_cases r <;> decide +kernel
  have := (binary_cover hc (by omega) hb.1 hv hw he).1
  omega

end A211384Short
#print axioms A211384Short.half_nine
#print axioms A211384Short.half_modulus
#print axioms A211384Short.binary_cover
#print axioms A211384Short.binary_descent
