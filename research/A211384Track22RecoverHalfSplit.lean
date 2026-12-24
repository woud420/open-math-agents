import A211384Track22RecoverHalfTotal

/-!
# Charging a quarter for powers and an eighth for products without a rise
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def LiftProduct (i : ℕ) : Prop := ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ i=r*s ∧
    Q r (s-1) < Q r s

noncomputable def liftDown (p u v : ℕ) : Finset ℕ := by
  classical
  exact (otherFalls p u v).filter fun i => LiftProduct i

theorem liftDown_iff : i ∈ liftDown p u v ↔ i ∈ otherFalls p u v ∧ LiftProduct i := by
  classical
  rw [liftDown,mem_filter]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.liftDown_iff
