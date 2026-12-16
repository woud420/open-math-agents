import A211384GrowthTripleHighOddScale

/-!
# Small windows selected using a finite table
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {G C : ℕ}
def tableExpense (p q : ℕ) := table5 (p*q) / Nat.lcm (table5 p) (table5 q)
theorem tableExpense_ok (hp : 0<p) (hq : 0<q) (hb : p*q≤2500000) :
    tableExpense p q = expense p q := by
  rw [tableExpense,expense,table_eq _ (Nat.mul_pos hp hq) hb,
    table_eq p hp ((Nat.le_mul_of_pos_right _ hq).trans hb),
    table_eq q hq ((Nat.le_mul_of_pos_left _ hp).trans hb)]

abbrev Mini (p q l x y : ℕ) := 0<l ∧ 0<x ∧ 0<y ∧ (¬2∣x ∨ ¬2∣y) ∧
  p*l<2*p*q ∧ x*y*l<2*p*q ∧ q≤y*l ∧ x*l<2*p*q

instance (p q l x y : ℕ) : Decidable (Mini p q l x y) := by unfold Mini;infer_instance
abbrev Cert (p q i j k x y z u v w : ℕ) :=
  Mini p q i x u ∧ Mini p q j y v ∧ Mini p q k z w ∧
  2 ≤ i ∧ p*j≤x*i ∧ p*k≤y*j ∧ 3*(p*i)<z*k

instance (p q i j k x y z u v w : ℕ) : Decidable (Cert p q i j k x y z u v w) := by
  unfold Cert
  infer_instance

def certSmall (p q : ℕ) : Prop :=
  let x := 2*((3*p+1)/4)+1
  let y := 2*((4*p+3)/6)+1
  Cert p q 2 3 4 x y x ((q+1)/2) ((q+2)/3) ((q+3)/4) ∨
    Cert p q 4 5 7 7 8 9 4 3 2 ∨ Cert p q 2 3 5 9 9 7 9 6 4
instance (p q : ℕ) : Decidable (certSmall p q) := by unfold certSmall;dsimp only;infer_instance

set_option maxHeartbeats 24000000 in
theorem small_certificate : ∀ i j : Fin 37,
    i.val.Prime → j.val.Prime → i.val < j.val → 12 ≤ tableExpense i.val j.val →
      certSmall i.val j.val := by decide +kernel

set_option maxHeartbeats 24000000 in
theorem even_certificate : ∀ j : Fin 64, j.val.Prime → tableExpense 2 j.val < 12 := by
  decide +kernel

end A211384GrowthTriple
#print axioms A211384GrowthTriple.small_certificate
#print axioms A211384GrowthTriple.even_certificate
