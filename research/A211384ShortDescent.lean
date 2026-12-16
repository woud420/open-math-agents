import A211384ShortAPSample
import A211384ShortModulus

/-!
# Descent at every large jump with a small doubling quotient and at 25q
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n q m : ℕ}

/-- No divisibility or congruence hypothesis on the index. -/
theorem jump_fifth (hn : 7≤n) (hv : mult 2 n=2) (hw : 4*a (n-1)≤3*a n)
    (he : ¬Earlier (2*n)) : 70*a (n/5)<a n := by
  have h₀ := low_double hn hv
  by_contra! ha
  have h₁ : a (2*n)≤140*a (n/5) := by rw [mult_eq 2 n,hv];omega
  have h₂ : 2^128 ≤ n/5 := by
    by_contra! h
    have := A211384Universal.Budget.effective (m:=n/5) (z:=2*n) (by omega) h.le (by omega)
    omega
  obtain ⟨t,hp,hl,hu,hr,hs⟩ := avoids_sample (m:=n/5) (n:=2*n) (d:=9) (H:=140)
    (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₂) (by omega) h₁
  exact hr (nine_modulus ⟨h₂.trans hl.le,hp,hs⟩ (by omega) hu hv hw h₁ he)

theorem fifth_descent (hn : 8≤n) (hv : mult 2 n=2)
    (hw : 2 < mult 2 (n-1)) (ha : a n≤70*a (n/5)) : Earlier (2*n) := by
  by_contra he
  have := (drop_two hn hv hw).1
  exact ha.not_gt (jump_fifth (by omega) hv (by omega) he)

theorem reset_descent (hm : 8≤5*m) (hv : mult 2 (5*m)=2)
    (hw : 2 < mult 2 (5*m-1)) (ha : a (5*m)≤70*a m) : Earlier (10*m) := by
  rw [show 10*m=2*(5*m) by omega]
  exact fifth_descent hm hv hw (by rwa [Nat.mul_div_cancel_left _ (by decide : 0<5)])

theorem five_descent (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (hw : 2 < mult 2 (25*q-1)) : Earlier (50*q) := by
  have ha := (five_double_reset hq hv hw).1
  have := hq.two_le
  rw [show 25*q=5*(5*q) by omega] at hv hw ha
  rw [show 50*q=10*(5*q) by omega]
  exact reset_descent (by omega) hv hw (by omega)

theorem five_previous (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (he : ¬Earlier (50*q)) : mult 2 (25*q-1)=2 := by
  have := hq.two_le
  have := mult_lower (by omega : 0<25*q-1) 2
  exact le_antisymm (le_of_not_gt (fun h => he (five_descent hq hv h))) this

end A211384Short
#print axioms A211384Short.jump_fifth
#print axioms A211384Short.fifth_descent
#print axioms A211384Short.reset_descent
#print axioms A211384Short.five_descent
#print axioms A211384Short.five_previous
