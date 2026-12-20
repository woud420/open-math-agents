import A211384Track22FiniteTieMassTail

/-!
# An elementary prime sum certificate through 31
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

def tieMassWeight (r : Nat) :=
  if Nat.Prime r then Nat.sqrt (10000^2/r^3)+1 else 0

theorem tie_mass_small (hr : Nat.Prime r) (hu : u^2*r^3≤y) :
    (10000*u)^2≤tieMassWeight r^2*y := by
  have ht := Nat.lt_succ_sqrt (10000^2/r^3)
  have hh := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hr.pos)).mp ht
  rw [Nat.succ_eq_add_one] at hh
  rw [tieMassWeight,if_pos hr,Nat.mul_pow,Nat.pow_two (Nat.sqrt _+1)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh.le) (Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.mul_le_mul_left _ hu))

theorem tie_mass_front {s : Finset Nat} {f : Nat → Nat}
    (hf : ∀ r∈s, (f r)^2*r^3≤y) (hs : ∀ r∈s, Nat.Prime r) :
    (10000*∑ r∈s, f r)^2≤(∑ r∈s, tieMassWeight r)^2*y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr,Finset.sum_insert hr,Nat.mul_add]
    exact tie_mass_add (tie_mass_small (hs r (Finset.mem_insert_self ..))
      (hf r (Finset.mem_insert_self ..))) (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
        (fun i hi=>hs i (Finset.mem_insert_of_mem hi)))

theorem tie_mass_weights : ∑ r∈Finset.range 32, tieMassWeight r ≤7900 := by
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.tie_mass_small
#print axioms A211384Rounding.tie_mass_front
#print axioms A211384Rounding.tie_mass_weights
