import A211384Track22FiniteSquareDilationDivisor

/-!
# Effective near-doubling growth at every single index
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

/-- Every interval [x,2x+8] has at least the stated gain. There is no
density exception, even if a doubling quotient was very small. -/
theorem Prior.dilation_shift (h : Prior n)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hx : 2^(k+20*H+6)≤x) (hy : 2*x+8≤y) (hn : y<n) :
    2^(k-24*H)*a x^(4*(20*H+1))<a y^(4*(20*H+1)) := by
  have hp := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx
  have h₀ : 4≤x := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 2≤k+20*H+6)) hx
  have hc := h.dilation_spacing hh hk hu hx (y:=x+4) le_rfl (by omega) (by omega)
    (Nat.le_refl _) (Nat.le_refl _)
  have h₁ : Q 2 x*a x≤a y := by rw [quot];exact term_mono (by omega)
  have h₂ : Q 2 (x+4)*a x≤a y := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : x≤x+4)))
    rw [quot]
    exact term_mono (by omega)
  have h₃ := Nat.mul_le_mul h₂ h₁
  rw [Nat.mul_mul_mul_comm] at h₃
  rw [show 4*(20*H+1)=2*(2*(20*H+1)) by omega,Nat.pow_mul,Nat.pow_two,Nat.pow_mul (a y),
    Nat.pow_two (a y)]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos
    (Nat.mul_pos (positive hp) (positive hp))))
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left h₃ _

theorem Prior.dilation_rise (h : Prior n)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hx : 2^(k+20*H+6)+4≤x) (hn : 2*x<n)
    (hb : Q 2 x≤b) (hc : (b*r)^(4*(20*H+1))≤2^(k-24*H)) :
    r*a (x-4)<a x := by
  have h₀ := Nat.pow_pos (n:=k+20*H+6) (by decide : 0<2)
  have h₁ := h.dilation_shift (y:=2*x) hh hk hu (by omega : 2^(k+20*H+6)≤x-4) (by omega) hn
  apply Nat.lt_of_not_ge
  intro ht
  have he := Nat.mul_le_mul hb ht
  rw [quot,←Nat.mul_assoc] at he
  have h₂ := Nat.pow_le_pow_left he (4*(20*H+1))
  rw [Nat.mul_pow] at h₂
  exact Nat.not_le_of_lt h₁ (Nat.le_trans h₂ (Nat.mul_le_mul_right _ hc))

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_shift
#print axioms A211384Rounding.Prior.dilation_rise
