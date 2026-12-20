import A211384Track22FiniteSevenCost

/-!
# Keeping the square-root term in a second triple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.seven_even_triple (h : Prior n)
    (ht : 7≤t) (hu : 11≤u) (hi : t<u) (hw : u<w) (hx : 32≤x)
    (he : d=2*(t*(u*(w*x)))) (hn : d≤n) :
    Q 2 (u*(w*x))*(Q 2 (t*(w*x))*Q 2 (t*(u*x)))*a (Nat.sqrt d)≤a (d-1) := by
  have hp := Nat.mul_le_mul hu (Nat.mul_le_mul (by omega : 1≤w) hx)
  have hq := Nat.mul_le_mul ht (Nat.mul_le_mul hu hx)
  have hr := Nat.mul_le_mul_left t (Nat.mul_le_mul_right x hw.le)
  have hs := Nat.mul_le_mul_right (w*x) hi.le
  have hm := Nat.mul_le_mul_right (u*(w*x)) ht
  have hz : 32*u≤t*(w*x) := by
    rw [Nat.mul_left_comm]
    have hh := Nat.mul_le_mul hw.le (Nat.mul_le_mul (by omega : 1≤t) hx)
    rwa [Nat.one_mul,Nat.mul_comm u 32] at hh
  have h₁ := six_even_root hz (by rw [he,Nat.mul_left_comm t u] : d=2*(u*(t*(w*x))))
  have h₂ : 6*(t*(w*x))≤5*(u*(w*x)) ∨ 14*(u*(w*x))≤d-1 := by
    by_cases hh : t=7
    · left
      rw [←Nat.mul_assoc 6,←Nat.mul_assoc 5]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_right (u*(w*x)) (by omega : 8≤t)
    right
    omega
  exact h.origin_three_even (by omega) hr hs (by omega) (by omega) h₂ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_even_triple
