import A211384Track22DoubleStep

/-!
# Bounding the price of a jump supported by two prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def AboveTwo := ∀ b u v : Nat, 0<v → 2*v<u →
    ∃ t, ∀ x y, t≤x → u*x≤v*y → b*a x<a y

theorem AboveTwo.triples (ha : AboveTwo) : TripleGrowth := by
  intro b
  obtain ⟨t,ht⟩ := ha b 3 1 (by decide) (by decide)
  refine ⟨t,?_⟩
  intro y hy
  have hh := ht y (3*y) hy (by omega)
  rw [←quot 3 y] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem pair_cost (hp : IsPrime p) (hq : 0<q) (hx : 0<x)
    (hc : cover p q (q*x)) : modulus (p*(q*x))*a x≤a (p*x)*a (q*x) := by
  have hz := Nat.mul_pos hq hx
  have hu := q_pos (by have := hp.large;omega : 0<p) hx
  have hd := Nat.dvd_trans (pitch_cover hp hq hx hc) (residual_dvd ..)
  have he := Nat.mul_le_mul_right (a (q*x)) (Nat.le_of_dvd hu hd)
  rw [pitch hp.large hz] at he
  have hh := Nat.mul_le_mul_right (a x) he
  rw [Nat.mul_right_comm (Q p x),quot] at hh
  exact hh

theorem cost_square (hc : Q 2 y≤b)
    (hm : a y≤b*modulus y) (hd : modulus y*a x≤a u*a v) :
    a (2*y)*a x≤b*b*(a u*a v) := by
  have hh := Nat.mul_le_mul_right (a y) hc
  rw [quot] at hh
  have hv := Nat.le_trans hh (Nat.mul_le_mul_left _ hm)
  rw [←Nat.mul_assoc] at hv
  exact Nat.le_trans (Nat.mul_le_mul_right (a x) hv)
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hd)

theorem Prior.force_ratio (h : Prior n) (hx : 1<x) (hy : 2*y<n)
    (hu : 0<u) (hv : 0<v) (ho : ¬2∣u ∨ ¬2∣v)
    (hl : u*(v*x)≤2*y) (hk : a (2*y)*a x≤b*(a (u*x)*a z)) :
    a (v*x)≤b*a z := by
  have hi := h.product hu hv hx ho (by omega)
  have hh := Nat.le_trans hi (Nat.mul_le_mul_right (a x) (term_mono hl))
  have hm := Nat.le_trans hh hk
  rw [Nat.mul_left_comm b] at hm
  exact Nat.le_of_mul_le_mul_left hm (positive (Nat.mul_pos hu (by omega)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.triples
#print axioms A211384Rounding.pair_cost
#print axioms A211384Rounding.cost_square
#print axioms A211384Rounding.Prior.force_ratio
