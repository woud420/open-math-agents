import A211384Track20FirstMargin

/-!
# The exact correction to the weighted increase at the first prime decrease
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
def expense (p q z t : ℕ) :=
  block p z t*mult q z+block q z t*mult p z

def correction (p q z t : ℕ) :=
  block p z t*block q z t+(lossAt p q z*a z+block (p*q) z t)*a t

theorem First.full (h : First p q z) (ht : 0<t) (hl : t<z) :
    rowProd p q z*(a z-a t)*a z+correction p q z t ≤ expense p q z t*a z := by
  have h₀ := increasing hl
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left hl h.hp.pos)
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left hl h.hq.pos)
  have h₃ : a (p*t)+block p z t=mult p z*a z :=
    (Nat.add_sub_of_le h₁.le).trans (mult_eq ..)
  have h₄ : a (q*t)+block q z t=mult q z*a z :=
    (Nat.add_sub_of_le h₂.le).trans (mult_eq ..)
  have h₅ : rowProd p q z*a z*a z+block p z t*block q z t=
      a (p*t)*a (q*t)+expense p q z t*a z := by
    unfold expense rowProd
    rw [show mult p z*mult q z*a z*a z=(mult p z*a z)*(mult q z*a z) by ring,
       add_mul, mul_assoc (block p z t),mul_assoc (block q z t),←h₃,←h₄]
    ring
  have h₆ := h.margin ht hl
  have h₇ := congrArg (fun x => rowProd p q z*x*a z) (Nat.sub_add_cancel h₀.le)
  unfold correction
  linarith only [h₅,h₆,h₇]

theorem First.full_recovery (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hw : charge p q z*a z <
      2*rowProd p q z*a z+correction p q z (z-1)) : Bad z ∧ Earlier (p*q*z) := by
  have h₀ := h.full (by omega : 0<z-1) (by omega)
  change expense p q z (z-1)*a z<_ at hw
  have h₁ := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right (h₀.trans_lt hw))
  rw [mul_comm 2] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have := increasing (show z-1<z by omega)
  have hb : Bad z := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₃ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₃ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.First.full
#print axioms A211384Track20.First.full_recovery
