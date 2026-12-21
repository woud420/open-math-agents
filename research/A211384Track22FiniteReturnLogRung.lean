import A211384Track22FiniteReturnLogHigh

/-!
# A straddle bound with centers spaced by a factor of sixty-four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The first center combines four successive doublings with one more
whose denominator lies just beyond the center. -/
theorem Prior.return_rung_start (h : Prior n) (hd : 1<d)
    (hw : 512*d≤w) (hn : 3*w<n) (hc : Q 2 w≤b) :
    ∃ y, 1<y ∧ 8*y≤w ∧ w≤16*y ∧ Q 2 d^5≤b*Q 17 y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<(2*w+4*d+16)/17)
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
theorem Prior.return_rung_step (h : Prior n) (hd : 1<d)
    (hw : 4096*d≤w) (hn : 3*w<n) (hc : Q 2 w≤b)
    (hx : 1<x) (hv : 512*x≤w)
    (hj : 17≤j) (hl : j≤29) (ho : ¬2∣j) :
    ∃ y, 1<y ∧ (j+1)*y≤2*w ∧ w≤30*y ∧
      Q 2 d*Q j x≤b*Q (j+2) y := by
  let i := 2*w/((j+1)*x)
  have h₀ := Nat.mul_le_mul_right x (by omega : j+1≤30)
  have hi : 1≤ i := Nat.div_pos (by omega) (by positivity)
  obtain ⟨k,hk,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<w)
  have h₇ := Nat.mul_div_le (2*w) ((j+1)*x)
  have h₈ := Nat.lt_mul_div_succ (2*w) (by positivity : 0<(j+1)*x)
  rw [Nat.mul_succ] at h₈
  change (j+1)*x*i≤2*w at h₇
  change 2*w<(j+1)*x*i+(j+1)*x at h₈
  rw [Nat.mul_assoc,Nat.mul_comm x i,Nat.add_mul,Nat.one_mul] at h₇ h₈
  have h₁₀ := Nat.mul_le_mul_right (i*x) hl
  have h₁₁ := Nat.mul_le_mul_right (i*x) hj
  have ht := Nat.mul_le_mul_right (a (i*x))
    (h.row (by omega : 0<j) hi hx (.inl ho) (by omega))
  have hm := Nat.mul_le_mul_right (a (k*d))
    (h.scale twoPrime hd hk (.inr ho') (by omega))
  rw [quot] at ht hm
  have hu := overlap (by omega) h₃ hc ht hm
  refine ⟨i*x,by omega,by rw [Nat.add_mul,Nat.one_mul];omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*x))
  rw [Nat.mul_assoc b,quot,Nat.add_mul j 2]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.return_rung_start
#print axioms A211384Rounding.Prior.return_rung_step
