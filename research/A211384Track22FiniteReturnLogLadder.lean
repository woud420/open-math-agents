import A211384Track22FiniteReturnLogMixedResult

/-!
# Straddling successive low doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The first center combines four successive doublings with one more
whose denominator lies just beyond the center. -/
theorem Prior.return_ladder_start (h : Prior n) (hd : 1<d)
    (hw : 1024*d≤w) (hn : 3*w<n) (hc : Q 2 w≤b) :
    ∃ y, 1<y ∧ y≤w ∧ w≤16*y ∧ Q 2 d^5≤b*Q 17 y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<w/8-4*d)
  obtain ⟨j,hj,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<w)
  have ht := h.repeat_odd hd hi ho (by
    rw [Nat.add_mul,Nat.one_mul]
    omega : 2^4*((i+1)*d)≤2*w+d) (by omega : 2*w<n)
  have hh := h.scale twoPrime hd hj (.inr ho') (by omega)
  have hm := Nat.mul_le_mul_right (a (j*d)) hh
  rw [quot] at hm
  have hu := overlap (Nat.le_refl _) h₃ hc ht hm
  refine ⟨i*d,by omega,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*d))
  rw [Nat.pow_succ',Nat.mul_assoc b,quot]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (term_mono (by omega)))

/-- An odd multiplier j can be placed across a new center,
paying one factor of b to advance the multiplier by two. -/
theorem Prior.return_ladder_step (h : Prior n) (hd : 1<d)
    (hw : 4096*d≤w) (hn : 3*w<n) (hc : Q 2 w≤b)
    (hx : 1<x) (hv : 4096*x≤w)
    (hj : 17≤j) (hl : j≤29) (ho : ¬2∣j) :
    ∃ y, 1<y ∧ y≤w ∧ w≤30*y ∧
      Q 2 d*Q j x≤b*Q (j+2) y := by
  have hv' : x+1≤2*w/j := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<j)).mpr
    have := Nat.mul_le_mul_left (x+1) hl
    rw [Nat.mul_comm (x+1) 29] at this
    omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<x) (by omega : 0<2*w/j-x)
  obtain ⟨k,hk,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<w)
  have h₅ := Nat.mul_le_mul_left j (by omega : i*x≤2*w/j)
  have h₆ := Nat.mul_le_mul_left j (by omega : 2*w/j+1≤ i*x+2*x)
  have h₇ := Nat.mul_div_le (2*w) j
  have h₈ := Nat.lt_mul_div_succ (2*w) (by omega : 0<j)
  have h₉ := Nat.mul_le_mul_right (2*x) hl
  have h₁₀ := Nat.mul_le_mul_right (i*x) hl
  have h₁₁ := Nat.mul_le_mul_right (i*x) hj
  rw [Nat.mul_add j (i*x)] at h₆
  have ht := Nat.mul_le_mul_right (a (i*x))
    (h.row (by omega : 0<j) hi hx (.inl ho) (by omega))
  have hm := Nat.mul_le_mul_right (a (k*d))
    (h.scale twoPrime hd hk (.inr ho') (by omega))
  rw [quot] at ht hm
  have hu := overlap (by omega) h₃ hc ht hm
  refine ⟨i*x,by omega,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*x))
  rw [Nat.mul_assoc b,quot,Nat.add_mul j 2]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.return_ladder_start
#print axioms A211384Rounding.Prior.return_ladder_step
