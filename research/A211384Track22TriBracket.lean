import A211384Track22TriNarrow

/-!
# Extra copies before and after the short gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tri_middle (h : Prior n) (hd : 1<d) (ht : 1000*d≤t) (hy : 2*t≤y)
    (hn : 2*y<n) : Q 2 d*a t≤a (2*y) := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<t)
  have ha := Nat.mul_le_mul_right (a (i*d)) (h.scale twoPrime hd hi (.inr ho) (by omega))
  rw [quot] at ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁))
    (Nat.le_trans ha (term_mono (by omega)))

theorem tri_bracket_cost (hz : 0<z) (h₁ : d*a z≤b*a t) (h₂ : d*a (2*y)≤b*a (5*z))
    (hs : i*a t≤k*a (2*y)) : d^2*i≤b^2*k*Q 5 z := by
  apply Nat.le_of_mul_le_mul_right _ (positive hz)
  calc
    d^2*i*a z = d*i*(d*a z) := by rw [Nat.pow_two];ac_rfl
    _ ≤ d*i*(b*a t) := Nat.mul_le_mul_left _ h₁
    _ = b*d*(i*a t) := by ac_rfl
    _ ≤ b*d*(k*a (2*y)) := Nat.mul_le_mul_left _ hs
    _ = b*k*(d*a (2*y)) := by ac_rfl
    _ ≤ b*k*(b*a (5*z)) := Nat.mul_le_mul_left _ h₂
    _ = b^2*k*Q 5 z*a z := by rw [Nat.mul_assoc _ (Q 5 z),quot,Nat.pow_two];ac_rfl

theorem Prior.tri_bracket (h : Prior n) (hd : 1<d) (ht : 1000*d≤t) (hy : 2*t≤y)
    (hl : 10*y≤21*t) (hn : 4*y<n) (hc : Q 2 t≤b) (hf : Q 2 y≤b) :
    ∃ z, 1<z ∧ z≤y ∧ ∀ i k, i*a t≤k*a (2*y) → Q 2 d^2*i≤b^2*k*Q 5 z := by
  let z := (9*t+9)/10
  have hz : 9*t≤10*z ∧ 10*z≤9*t+9 := by unfold z;omega
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<z)
  obtain ⟨j,hj,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<y)
  have ha := Nat.mul_le_mul_right (a (i*d)) (h.scale twoPrime hd hi (.inr ho) (by omega))
  have hb := Nat.mul_le_mul_right (a (j*d)) (h.scale twoPrime hd hj (.inr ho') (by omega))
  have he := Nat.mul_le_mul_right (a t) hc
  have hh := Nat.mul_le_mul_right (a y) hf
  rw [quot] at ha hb he hh
  have hv : Q 2 d*a z≤b*a t := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁))
    (Nat.le_trans ha (Nat.le_trans (term_mono (by omega)) he))
  have hw : Q 2 d*a (2*y)≤b*a (5*z) := by
    have hs := Nat.mul_le_mul_left (Q 2 d) (Nat.le_trans hh (Nat.mul_le_mul_left _ (term_mono h₃)))
    rw [Nat.mul_left_comm _ b] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.le_trans hb (term_mono (by omega))))
  exact ⟨z,by omega,by omega,fun _ _ hs => tri_bracket_cost (by omega) hv hw hs⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tri_middle
#print axioms A211384Rounding.tri_bracket_cost
#print axioms A211384Rounding.Prior.tri_bracket
