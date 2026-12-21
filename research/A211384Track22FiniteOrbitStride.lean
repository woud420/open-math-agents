import A211384Track22FiniteOrbitChain
import A211384Track22FiniteReturnLogRung

/-!
# Straddling a center with a doubling or a tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_stride (h : Prior n) (hd : 1<d)
    (hm : m=2 ∨ m=3) (hw : 2^960*d≤w) (hn : 4*w<n) (hc : Q 2 w≤b)
    (hx : 1<x) (hv : 2^960*x≤w)
    (hj : 3≤j) (hl : j≤2^304) (ho : ¬2∣j) (ht : m*j<2*t) :
    ∃ y, 1<y ∧ y≤w ∧ w≤j*y ∧ Q m d*Q j x≤b*Q t y := by
  have h₁ := Nat.mul_le_mul_right x hl
  have h₂ : j*x≤2*w := by omega
  let i := 2*w/(j*x)
  have hi : 1≤ i := Nat.div_pos h₂ (by positivity)
  have h₃ : j*(i*x)≤2*w := by
    rw [Nat.mul_comm i x,←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have h₄ : 2*w<j*(i*x)+j*x := by
    rw [Nat.mul_comm i x,←Nat.mul_assoc,←Nat.mul_succ]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have h₅ := Nat.mul_le_mul_right (i*x) hl
  have h₆ := Nat.mul_le_mul_right (i*x) hj
  obtain ⟨k,hk,ho',h₇,h₈⟩ := odd_above (by omega : 0<d) (by omega : 0<w)
  have h₉ : m*(k*d)≤t*(i*x) := by
    have hh := Nat.mul_le_mul_right (i*x) ht
    rw [Nat.succ_mul, Nat.mul_assoc m, Nat.mul_assoc 2] at hh
    rcases hm with rfl|rfl <;> omega
  have h₁₀ := Nat.mul_le_mul_right (a (i*x))
    (h.row (by omega : 0<j) hi hx (.inl ho) (by omega))
  have h₁₁ := Nat.mul_le_mul_right (a (k*d))
    (h.row (by omega : 0<m) hk hd (.inr ho') (by rcases hm with rfl|rfl <;> omega))
  rw [quot] at h₁₀ h₁₁
  have h₁₂ := overlap h₃ h₇ hc h₁₀ h₁₁
  refine ⟨i*x,by omega,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*x))
  rw [Nat.mul_assoc b,quot]
  exact Nat.le_trans h₁₂ (Nat.mul_le_mul_left _ (term_mono h₉))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_stride
