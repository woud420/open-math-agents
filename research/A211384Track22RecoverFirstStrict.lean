import A211384Track22RecoverFirstCorner
import A211384Track22ActualSixCost

/-!
# The large jump becomes compulsory in the minimal prime-base rise case
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.strict (h : FirstTie n z x y) (hd : a n*a z < a x*a y) :
    FirstTilt n z x y := by
  refine ⟨⟨h.base,h.left,h.right,h.fit,hd⟩,?_,fun _ _ _ ht => h.last _ _ _ ht.contact⟩
  intro i b u v hi ht
  rcases h.previous ht.base ht.left ht.right hi ht.fit with hh|hh
  · exact hh.not_ge ht.loss.le
  exact ht.loss.ne hh.2.2.2.2

theorem FirstTie.jump_forced (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 150 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    Q 2 (z-1)+3 ≤ Q 2 z ∧ Q 2 z-3 ≤ a (2*z-1)-a (2*z-2) ∧
    Q 2 z-3 ≤ modulus (2*z-1) ∧ ¬(2*z-1).Prime := by
  have he : FirstTilt n z (2*z) (3*z) := by
    apply h.strict
    rw [h.corner.1,show 6*z=2*(3*z) by omega,←quot 2 (3*z),←quot 2 z,
      Nat.mul_right_comm (Q 2 (3*z))]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hd (positive (by omega)))
      (positive (by omega))
  have hl := (h.before_six (by omega : 2 < z-1) (by omega)).1
  exact (he.six_jump_alternative hp hz hu hf).resolve_left (fun hh => hl.ne hh.1.symm)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.strict
#print axioms A211384Rounding.LastFall.FirstTie.jump_forced
