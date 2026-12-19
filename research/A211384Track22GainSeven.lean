import A211384Track22Straddle

/-!
# Four copies of a smaller doubling quotient at scale seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem triple_stack (hx : 0<x) (hx' : x≤y) (hl : 2*y≤z)
    (hu : 3*z≤w) (hw : w≤7*x)
    (hy : d≤Q 2 y) (hz : d*d≤b*Q 3 z) (hd : d≤Q 2 w)
    (hc : Q 2 (7*x)≤b) : (d*d)*(d*d)≤b*b*Q 7 x := by
  have hi := Nat.mul_le_mul hy hd
  have hh := Nat.mul_le_mul hi hz
  rw [Nat.mul_left_comm _ b] at hh
  apply Nat.le_trans hh
  rw [Nat.mul_assoc b b]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  have h₁ := Nat.mul_le_mul_left (Q 2 y) (term_mono hx')
  rw [quot] at h₁
  have h₂ := Nat.mul_le_mul_left (Q 3 z) (Nat.le_trans h₁ (term_mono hl))
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_left (Q 2 w) (Nat.le_trans h₂ (term_mono hu))
  rw [quot] at h₃
  have h₄ := Nat.mul_le_mul_right (a (7*x)) hc
  rw [quot] at h₄
  rw [Nat.mul_comm (Q 2 y),Nat.mul_assoc (Q 2 w),Nat.mul_comm (Q 2 y),Nat.mul_assoc (Q 2 w),
    Nat.mul_assoc (Q 3 z),Nat.mul_assoc b,quot]
  exact Nat.le_trans h₃ (Nat.le_trans (term_mono (by omega)) h₄)

theorem Prior.seven_gain (h : Prior n) (hd : 1<d) (hl : 80*d≤x)
    (hn : 2*(7*x)<n) (hc : Q 2 x≤b) (hh : Q 2 (7*x)≤b) :
    (Q 2 d*Q 2 d)*(Q 2 d*Q 2 d)≤b*b*Q 7 x := by
  let u := (7*x+9)/10
  have hu : 7*x≤10*u ∧ 10*u≤7*x+9 := by unfold u;omega
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  obtain ⟨j,hj,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<9*u)
  have hs := h.straddle_three hd (by omega : u+2*d≤x) (by omega) (by omega) hc
  have ht := h.scale threePrime (by omega : 1<u) (by decide : 0<3)
    (.inl (by decide)) (by omega)
  exact triple_stack (by omega : 0<x) h₁ (by omega : 2*(i*d)≤3*u) (by omega)
    (by omega : j*d≤7*x) (h.scale twoPrime hd hi (.inr ho) (by omega))
    (Nat.le_trans hs (Nat.mul_le_mul_left b ht))
    (h.scale twoPrime hd hj (.inr ho') (by omega)) hh

end A211384Rounding
#print axioms A211384Rounding.triple_stack
#print axioms A211384Rounding.Prior.seven_gain
