import A211384Track22FiniteReturnTraceEdge

/-!
# The exact surviving denominator at every new step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The amount forced by a rise from the base x to the next multiple r*x. -/
def returnCost (x r : Nat) := residual (Q 2 x) (Q r x)

theorem return_cost (hx : 1<x) (hr : 0<r)
    (ht : Q 2 x<Q 2 (x*r)) : Q 2 x+returnCost x r≤Q 2 (x*r) := by
  have h₁ := Nat.dvd_sub (return_trace_dvd hx hr) (residual_dvd ..)
  have := Nat.le_of_dvd (by omega) h₁
  unfold returnTrace at this
  unfold returnCost
  omega

theorem return_cost_higher (hx : 1<q) (hi : 0< i) :
    returnTrace q (r*i) ∣ returnCost (q*i) r := by
  have hn := Nat.mul_pos (by omega : 0<q) hi
  have ht := q_pos (by decide : 0<2) hn
  have h₁ := (residual_spec ht).mp (dvd_refl _ : returnCost (q*i) r ∣ returnCost (q*i) r)
  have h₂ := (residual_spec (q_pos (by decide : 0<2) (by omega : 0<q))).mp
    (show returnTrace q i∣Q 2 (q*i) from return_trace_dvd hx hi)
  unfold returnTrace
  apply (residual_spec (q_pos (by decide : 0<2) (by omega : 0<q))).mpr
  rw [q_mul hi (by omega),Nat.mul_comm i q,
    ←Nat.mul_assoc]
  exact Nat.dvd_trans h₂ (Nat.mul_dvd_mul_right h₁ _)

def returnCostSum (q : Nat) : List Nat → Nat
  | [] => 0
  | r::l => returnCost (q*l.prod) r + returnCostSum q l

end A211384Rounding
#print axioms A211384Rounding.return_cost
#print axioms A211384Rounding.return_cost_higher
