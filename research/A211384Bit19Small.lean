import A211384Bit19Tests
import A211384Reflect19Composite

/-!
# All small bases for the fourfold comparison
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem four_start (hw : Four) (hm : 10≤ m) : 30*a m≤a (4*m) := by
  by_cases hl : 200≤ m
  · exact A211384Reflect19.composite_four (by omega) (hw m hl)
  have hn : ∀ i : Fin 200, 10≤ i.val → 30*table5 i.val ≤ table5 (4*i.val) := by
    decide +kernel
  rw [←table_eq m (by omega) (by omega),←table_eq (4*m) (by omega) (by omega)]
  exact hn ⟨m,by omega⟩ hm

theorem two_steps (hy : 2≤y) (hy' : y≤4) :
    28^2*a (2*y)<a (2*(4^2*y)) := by
  rw [←table_eq (2*y) (by omega) (by omega),←table_eq (2*(4^2*y)) (by omega) (by omega)]
  interval_cases y <;> decide +kernel

theorem beyond (hy : 2≤y) (hy' : y≤4) (hx : 5*y<x) :
    28*a (2*y)<a (2*x) := by
  apply lt_of_lt_of_le _ (increasing.monotone (by omega : 2*(5*y+1)≤2*x))
  rw [←table_eq (2*y) (by omega) (by omega),←table_eq (2*(5*y+1)) (by omega) (by omega)]
  interval_cases y <;> decide +kernel

theorem repeat_large (hw : Four) (hy : 5≤y) (ho : 4^i*y≤x) (hi : 0< i) :
    28^i*a (2*y)<a (2*x) := by
  induction i generalizing x with
  | zero => omega
  | succ i ih =>
    rw [pow_succ',mul_assoc] at ho
    have ht := Nat.le_mul_of_pos_left y (by positivity : 0<4^i)
    have hh := four_start hw (by omega : 10≤2*(4^i*y))
    have ha := pos (2*(4^i*y)) (by omega)
    have h₀ : 28^i*a (2*y)≤a (2*(4^i*y)) := by
      rcases Nat.eq_zero_or_pos i with hh'|hh'
      · simp [hh']
      exact (ih le_rfl hh').le
    rw [pow_succ',mul_assoc]
    have := increasing.monotone (show 4*(2*(4^i*y))≤2*x by omega)
    omega

theorem all_scales (hw : Four) (hy : 2≤y) (ho : 4^i*y≤x) (hi : 0< i)
    (hs : 5≤y ∨ 5*y<x ∨ 2≤ i) : 28^i*a (2*y)<a (2*x) := by
  by_cases hl : 5≤y
  · exact repeat_large hw hl ho hi
  by_cases hi' : i=1
  · rw [hi',pow_one]
    exact beyond hy (by omega) (by omega)
  have hu := two_steps hy (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2≤ i by omega)
  rw [hj,add_comm,pow_add,mul_assoc] at ho
  rw [hj,add_comm,pow_add,mul_assoc]
  rcases Nat.eq_zero_or_pos j with h|h
  · simp only [h,pow_zero,one_mul] at ho ⊢
    exact hu.trans_le (increasing.monotone (by omega))
  exact (Nat.mul_le_mul_left (28^j) hu.le).trans_lt
    (repeat_large hw (by omega) ho h)

end A211384Bit19
#print axioms A211384Bit19.four_start
#print axioms A211384Bit19.all_scales
