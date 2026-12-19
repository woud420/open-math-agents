import A211384Track22SevenFar

/-!
# Three disjoint copies for small multipliers of a sevenfold quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem three_copies (hu : 0<u) (ht : 11*u≤3*t ∨ 15*u≤7*t ∧ t≤3*u) :
    ∃ k, 0<k ∧ ¬2∣k ∧ t≤k*u ∧ (4*k+3)*u≤7*t := by
  rcases ht with ht|ht
  · obtain ⟨k,hk,ho,hl,hv⟩ := odd_above hu (by omega : 0<t)
    exact ⟨k,hk,ho,hl,by rw [Nat.add_mul,Nat.mul_assoc];omega⟩
  exact ⟨3,by decide,by decide,ht.2,ht.1⟩

theorem triple_double (hx : 0<x) (hl : x≤y) (hu : 2*y≤z) (ht : 2*z≤w)
    (hw : w≤7*x) (hy : d≤Q 2 y) (hz : d≤Q 2 z) (hd : d≤Q 2 w)
    (hc : Q 2 (7*x)≤b) : d^3≤b*Q 7 x := by
  have h₁ := Nat.mul_le_mul_left d (term_mono hl)
  have hi := Nat.le_trans h₁ (Nat.mul_le_mul_right _ hy)
  rw [quot] at hi
  have h₂ := Nat.mul_le_mul_left d (Nat.le_trans hi (term_mono hu))
  have hj := Nat.le_trans h₂ (Nat.mul_le_mul_right _ hz)
  rw [quot] at hj
  have h₃ := Nat.mul_le_mul_left d (Nat.le_trans hj (term_mono ht))
  have hk := Nat.le_trans h₃ (Nat.mul_le_mul_right _ hd)
  rw [quot] at hk
  have h₄ := Nat.mul_le_mul_right (a (7*x)) hc
  rw [quot] at h₄
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc b,quot]
  exact Nat.le_trans hk (Nat.le_trans (term_mono (by omega)) h₄)

theorem Prior.seven_cubic (h : Prior n) (hd : 1<d) (ht : 0<t)
    (hl : 11*d≤3*t ∨ 15*d≤7*t ∧ t≤3*d)
    (hn : 2*(7*t)<n) (hc : Q 2 (7*t)≤b) : Q 2 d^3≤b*Q 7 t := by
  obtain ⟨k,hk,ho,hh,hu⟩ := three_copies (by omega : 0<d) hl
  have he : 2*(k*d)≤(2*k+1)*d := by rw [Nat.add_mul,Nat.mul_assoc];omega
  have hf : 2*((2*k+1)*d)≤(4*k+3)*d := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 4]
    omega
  exact triple_double ht hh he hf hu (h.scale twoPrime hd hk (.inr ho) (by omega))
    (h.scale twoPrime hd (by omega) (.inr (by omega)) (by omega))
    (h.scale twoPrime hd (by omega) (.inr (by omega)) (by omega)) hc

end A211384Rounding
#print axioms A211384Rounding.three_copies
#print axioms A211384Rounding.triple_double
#print axioms A211384Rounding.Prior.seven_cubic
