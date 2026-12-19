import A211384Track22Exact

/-!
# Maximizing the loss at a fixed product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


/-- Primality via the two possible divisors. -/
structure IsPrime (p : Nat) : Prop where
  large : 1<p
  factors : ∀ d, d∣p → d=1 ∨ d=p

structure Pair (p q : Nat) : Prop where
  left : IsPrime p
  right : IsPrime q
  odd : p≠2 ∨ q≠2

def value (p q z : Nat) := Q p z*a (q*z)

def Prior (n : Nat) := ∀ p q z, Pair p q → 1<z → p*q*z<n → Q p z≤Q p (q*z)

structure Peak (p q z : Nat) : Prop where
  pair : Pair p q
  base : 1<z
  before : Prior (p*q*z)
  loss : Q p (q*z)<Q p z
  best : ∀ u v t, Pair u v → 1<t → u*v*t=p*q*z → value u v t≤value p q z

theorem value_symm (p q z : Nat) : value p q z=value q p z := by
  unfold value
  rw [←quot q z,←quot p z,Nat.mul_left_comm]

theorem value_top (hq : 0<q) (hz : 0<z) :
    Q p (q*z)<Q p z ↔ a (p*q*z)<value p q z := by
  rw [value,Nat.mul_assoc,←quot p (q*z)]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h (positive (Nat.mul_pos hq hz)),
    Nat.lt_of_mul_lt_mul_right⟩

theorem Peak.symm (h : Peak p q z) : Peak q p z := by
  have hl := h.pair.left.large
  have hr := h.pair.right.large
  have hz := h.base
  refine ⟨⟨h.pair.right,h.pair.left,h.pair.odd.symm⟩,hz,?_,?_,?_⟩
  · rw [Nat.mul_comm q p]
    exact h.before
  · apply (value_top (by omega) (by omega)).mpr
    rw [Nat.mul_comm q p,value_symm]
    exact (value_top (by omega) (by omega)).mp h.loss
  rw [value_symm q p,Nat.mul_comm q p]
  exact h.best

theorem Peak.crossing (h : Peak p q z) (hz : 3≤z) : Crossing p q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  refine ⟨hp,hq,hz,h.loss,h.before p q _ h.pair (by omega) ?_⟩
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))

theorem Peak.exchange (h : Peak p q (r*x)) (hr : IsPrime r)
    (ho : p≠2 ∨ r≠2) (hx : 0<x) : Q p (q*x)≤Q p (r*x) := by
  have hh := h.pair.right.large
  have hi := lt_index hh hx
  have he : p*r*(q*x)=p*q*(r*x) := by
    rw [Nat.mul_assoc,Nat.mul_assoc p q,Nat.mul_left_comm r q]
  have hb := h.best p r (q*x) ⟨h.pair.left,hr,ho⟩ (by omega) he
  rw [value,value,Nat.mul_left_comm r q] at hb
  exact Nat.le_of_mul_le_mul_right hb
    (positive (Nat.mul_pos (by omega) (Nat.mul_pos (by have := hr.large;omega) hx)))

theorem Peak.chain (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) : Q p x≤Q p (q*x) ∧ Q p (q*x)≤Q p (r*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  exact ⟨h.before p q x h.pair hx
    (Nat.mul_lt_mul_of_pos_left (lt_index hr.large (by omega))
      (Nat.mul_pos (by omega) (by omega))),h.exchange hr ho (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.value_symm
#print axioms A211384Rounding.Peak.symm
#print axioms A211384Rounding.Peak.crossing
#print axioms A211384Rounding.Peak.exchange
#print axioms A211384Rounding.Peak.chain
