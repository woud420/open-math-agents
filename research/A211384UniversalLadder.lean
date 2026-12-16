import A211384UniversalTwo
import A211384GlobalTriple

/-!
# Iterating doubling bounds inside an index with two prime bases
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth A211384Prong A211384Drop
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n q z p : ℕ}

/-- For larger prime bases there is room for several disjoint growth intervals. -/
theorem ladder (h : TwoBases p q z) (hn : 8 ≤ p*q*z) (hu : p*q*z ≤ 2^128)
    (hv : mult 2 (p*q*z)=2) (hw : 2 < mult 2 (p*q*z-1)) (hs : p ≤ 4000) :
    (5 ≤ p → 432 < top p q z) ∧
    (6 ≤ p → 31622 < top p q z) ∧
    (17 ≤ p → 126489 < top p q z) ∧
    (19 ≤ p → 9259038 < top p q z) := by
  let d := q*z
  have hl := low_double (by omega) hv
  have hd : p*q*z=p*d := mul_assoc p q z
  have h₀ : 600≤d := by
    by_contra! he
    have := Nat.mul_le_mul hs he.le
    omega
  have hh : d≤p*q*z := by rw [hd];exact Nat.le_mul_of_pos_left _ h.1.pos
  have h₁ := A211384Global.triple (show 0<d by omega)
  have h₂ (c m : ℕ) (hi : 0 < m) (hr : 5*m≤3*(p*q*z)) (hg : c*a d < 108*a m) :
      c<top p q z := by
    have ht := (drop_modulus hn hu hv hw hi hr).1
    rw [top_eq h] at ht
    exact Nat.lt_of_mul_lt_mul_right (hg.trans ht)
  have h₃ : 432 < top p q z ∨ p < 5 := by
    by_cases hp : 5 ≤ p
    · have hr := Nat.mul_le_mul_right d hp
      have ht := (drop_modulus hn hu hv hw (show 0<3*d by omega) (by omega)).1
      rw [top_eq h] at ht
      exact .inl (Nat.lt_of_mul_lt_mul_right
        (show 432*a d<top p q z*a d by
          change 108*a (3*d)<top p q z*a d at ht
          omega))
    exact .inr (by omega)
  let e := (10*d+2)/3
  have he : 10*d≤3*e ∧ 3*e≤10*d+2 := by unfold e;omega
  have h₄ := effective h₀ (by omega) (show 10*d≤3*e+6 by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · intro hp
    have := Nat.mul_le_mul_right d hp
    exact h₂ _ e (by omega) (by omega) (by omega)
  · intro hp
    have := Nat.mul_le_mul_right d hp
    have := effective (m:=3*d) (by omega) (by omega) (z:=10*d) (by omega)
    exact h₂ _ (10*d) (by omega) (by omega) (by omega)
  intro hp
  have := Nat.mul_le_mul_right d hp
  let f := (10*e+2)/3
  have hf : 10*e≤3*f ∧ 3*f≤10*e+2 := by unfold f;omega
  have := effective (m:=e) (by omega) (by omega) (z:=f) (by omega)
  exact h₂ _ f (by omega) (by omega) (by omega)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.ladder
