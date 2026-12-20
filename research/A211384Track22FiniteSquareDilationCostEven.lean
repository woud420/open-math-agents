import A211384Track22FiniteSquareDilationCostPair

/-!
# Effective cost of an even index with at most two prime divisors
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

/-- A finite relation between the proposed cap and a binary scale. -/
structure DilationSmall (k H b : ℕ) : Prop where
  depth : 10≤H
  bits : k<2^H
  room : 24*H≤k
  base : 3≤b
  initial : a 40≤b
  cap : b^(16*(20*H+1))≤2^(k-24*H)

def dilationStart (k H : ℕ) := 2^(k+20*H+6)

theorem DilationSmall.size (hc : DilationSmall k H b) : 1000≤dilationStart k H := by
  have := hc.depth
  exact Nat.le_trans (by decide : 1000≤2^10)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤k+20*H+6))

theorem DilationSmall.paid (hc : DilationSmall k H b) (h : Prior n)
    (hx : dilationStart k H≤x) (hy : 2*x+8≤y) (hn : y<n) :
    b^4*a x<a y := by
  have ht := h.dilation_shift hc.depth hc.bits hc.room hx hy hn
  apply Nat.lt_of_not_ge
  intro he
  have hi := Nat.pow_le_pow_left he (4*(20*H+1))
  rw [Nat.mul_pow,←Nat.pow_mul,show 4*(4*(20*H+1))=16*(20*H+1) by omega] at hi
  exact Nat.not_le_of_lt ht (Nat.le_trans hi (Nat.mul_le_mul_right _ hc.cap))

theorem DilationSmall.even_cost (hc : DilationSmall k H b) (h : Prior n)
    (hx : 0<x) (hq : 3≤q) (ho : ¬2∣q) (hy : 4*(q*x)<n)
    (he : a (4*(q*x))*a x≤b*b*(a (2*x)*a (q*x))) :
    q*x<3*dilationStart k H := by
  have ht := hc.size
  have hb := hc.base
  have hp := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 3≤4)
  apply Nat.lt_of_not_ge
  intro hl
  rw [←Nat.pow_two] at he
  by_cases hs : x≤20
  · have hv := Nat.le_mul_of_pos_right (a (4*(q*x))) (positive hx)
    have ha := Nat.le_trans hv (Nat.le_trans he (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega : 2*x≤40)) hc.initial))))
    rw [←Nat.mul_assoc (b^2),←Nat.pow_succ] at ha
    exact Nat.not_le_of_lt (hc.paid h (by omega : dilationStart k H≤q*x)
      (by omega) hy) (Nat.le_trans ha (Nat.mul_le_mul_right _ hp))
  by_cases hh : q=3
  · subst q
    have ha := h.three_cost (by omega) hy he
    rw [←Nat.pow_add] at ha
    exact Nat.not_le_of_lt (hc.paid h (by omega : dilationStart k H≤2*x)
      (by omega : 2*(2*x)+8≤5*x) (by omega)) ha
  by_cases hh' : q=5
  · subst q
    obtain ⟨i,hi,ha⟩ := h.five_cost (by omega) hy he
    rw [←Nat.pow_add] at ha
    have hv : 2*(2*x)+8≤5*i := by omega
    exact Nat.not_le_of_lt (hc.paid h (by omega : dilationStart k H≤2*x)
      le_rfl (by omega)) (Nat.le_trans (term_mono hv) ha)
  obtain ⟨t,ht',hi,ha⟩ := h.seven_cost (by omega) (by omega) ho hy he
  rw [←Nat.pow_add] at ha
  have := Nat.mul_le_mul_right x (by omega : q-2≤q)
  exact Nat.not_le_of_lt (hc.paid h (by omega : dilationStart k H≤t)
    (by omega : 2*t+8≤(q-2)*x) (by omega)) ha

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.paid
#print axioms A211384Rounding.DilationSmall.even_cost
