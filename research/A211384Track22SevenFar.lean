import A211384Track22GainSeven

/-!
# A sevenfold square bound at widely separated divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem bound_seven (hx : 1<x) (hc : Q 2 x≤b) (h₁ : Q 2 (2*x)≤d)
    (h₂ : Q 2 (4*x)≤d) : Q 7 x≤b*(d*d) := by
  have hi := Nat.mul_le_mul_right (a (4*x)) h₂
  rw [quot,show 2*(4*x)=8*x by omega] at hi
  have hh := Nat.mul_le_mul_right (a (2*x)) h₁
  rw [quot,show 2*(2*x)=4*x by omega] at hh
  have hu := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hu
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_comm b,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega)) (Nat.le_trans hi
    (Nat.mul_le_mul_left _ (Nat.le_trans hh (Nat.mul_le_mul_left _ hu))))

theorem Prior.seven_far (h : Prior n) (hx : 1<x) (hl : 320*x≤y)
    (hn : 2*(7*y)<n) (hc : Q 2 x≤b) (hy : Q 2 y≤b) (hh : Q 2 (7*y)≤b) :
    Q 7 x*Q 7 x≤b^4*Q 7 y := by
  let d := max (Q 2 (2*x)) (Q 2 (4*x))
  have hd : d*d*(d*d)≤b*b*Q 7 y := by
    unfold d
    rcases Nat.le_total (Q 2 (2*x)) (Q 2 (4*x)) with he|he
    · rw [Nat.max_eq_right he]
      exact h.seven_gain (by omega) (by omega) hn hy hh
    rw [Nat.max_eq_left he]
    exact h.seven_gain (by omega) (by omega) hn hy hh
  have hb := bound_seven hx hc (Nat.le_max_left _ (Q 2 (4*x))) (Nat.le_max_right ..)
  have hi := Nat.mul_le_mul hb hb
  rw [Nat.mul_mul_mul_comm] at hi
  have ht := Nat.le_trans hi (Nat.mul_le_mul_left _ hd)
  rw [←Nat.mul_assoc,←Nat.pow_two (b*b),←Nat.pow_two b,←Nat.pow_mul] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.bound_seven
#print axioms A211384Rounding.Prior.seven_far
