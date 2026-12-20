import A211384Track22FiniteTieFarOdd

/-!
# Two external doubling quotients with different cofactors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_special (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hu : 11≤u) (hy : 0<y) (hn : 5*(t*x)<n)
    (hl : 5*(t*x)<30*(u*y)) (hd : 30*(u*y)≤6*(t*x)) :
    Q 2 (15*y)*(Q 2 (15*x)*(30*(u*y)))≤a (3*(u*y)) := by
  have hv := Nat.mul_le_mul_right y hu
  by_cases hh : u≤80000
  · have h₁ := Nat.mul_le_mul_right y hh
    have h₂ := h.tie_fifteen_pay ht hx hl (by omega : 30*(u*y)≤160000*(15*y)) (by omega)
    have h₃ := Nat.mul_le_mul_left (Q 2 (15*y)) h₂
    rw [quot] at h₃
    exact Nat.le_trans h₃ (term_mono (by omega))
  let b := t/12
  have hb : 600≤b ∧ 12*b≤t ∧ t≤13*b := by unfold b;omega
  have h₁ := Nat.mul_le_mul_right x hb.2.1
  have h₂ := Nat.mul_le_mul_right x hb.2.2
  rw [Nat.mul_assoc] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right y (by omega : 80000≤u)
  have h₄ := h.tie_fifteen_shift hb.1 hx (by omega)
  let c := u/30
  have hc : 600≤c ∧ 30*c≤u ∧ u≤31*c := by unfold c;omega
  have h₇ := Nat.mul_le_mul_right y hc.2.1
  have h₈ := Nat.mul_le_mul_right y hc.2.2
  rw [Nat.mul_assoc] at h₇ h₈
  have h₉ := h.tie_fifteen_shift hc.1 hy (by omega)
  have h₁₀ := h.small_square (by omega : 58≤2*(c*y)) (by omega)
  have h₁₁ := Nat.mul_le_mul_left (2*(c*y)) (by omega : 600≤2*(c*y))
  rw [Nat.mul_comm _ 600] at h₁₁
  have ha := Nat.le_trans (Nat.mul_le_mul_left (Q 2 (15*y))
    (by omega : 30*(u*y)≤a (2*(c*y)))) h₉
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans ha (term_mono (by omega : 5*(c*y)≤2*(b*x)))))
    (Nat.le_trans h₄ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_special
