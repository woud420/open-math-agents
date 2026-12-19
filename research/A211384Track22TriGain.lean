import A211384Track22TriOdd

/-!
# Four powers of a doubling quotient at a third low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_four_cost (hd : d^2≤b^2*u) (he : d^2≤b^2*v)
    (hl : v*u≤b*w) : d^4≤b^5*w := by
  have hh := Nat.mul_le_mul he hd
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm,←Nat.pow_add] at hh
  have hi := Nat.le_trans hh (Nat.mul_le_mul_left _ hl)
  rw [←Nat.mul_assoc,←Nat.pow_succ] at hi
  exact hi

theorem Prior.tri_gain (h : Prior n) (hd : 1<d) (hx : 1000*d≤x) (hw : 10000≤x)
    (ht : 21*x≤10*t) (hy : 2*t≤y) (hn : 4*y<n)
    (hc : Q 2 x≤b) (hf : Q 2 t≤b) (hg : Q 2 y≤b) :
    ∃ z, 1<z ∧ z≤y ∧ Q 2 d^4≤b^5*Q 3 z := by
  obtain ⟨ha,_⟩ := h.tri_band hd hx hw ht (by omega) hc hf
  obtain ⟨k,m,u,v,hk,hm,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := tri_window (by omega) hy
  have he := h.scale twoPrime (by omega : 1<u) hi (.inr hk) (by omega)
  have hh := h.scale twoPrime (by omega : 1<v) hj (.inr hm) (by omega)
  have := Nat.le_mul_of_pos_left u hi
  exact ⟨k*u,by omega,h₅,tri_four_cost (Nat.le_trans (ha u h₁ h₂)
    (Nat.mul_le_mul_left _ he)) (Nat.le_trans (ha v h₃ h₄) (Nat.mul_le_mul_left _ hh))
    (tri_overlap (by omega) (Nat.le_refl _) (by omega) h₆ h₇ hg)⟩

end A211384Rounding
#print axioms A211384Rounding.tri_four_cost
#print axioms A211384Rounding.Prior.tri_gain
