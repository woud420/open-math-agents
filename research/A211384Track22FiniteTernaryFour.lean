import A211384Track22FiniteTernaryLane
import A211384Track22FiniteSpanFar

/-!
# Only four exceptional sets of four odd primes starting at three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TernaryFour (r s t : Nat) :=
  (r=5 ∧ s=7 ∧ t=11) ∨ (r=5 ∧ s=7 ∧ t=13) ∨ (r=5 ∧ s=11 ∧ t=13) ∨
  (r=7 ∧ s=11 ∧ t=13)

theorem Prior.ternary_four (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hi : 3<r) (hj : r<s) (hk : s<t)
    (hc : SpanSupport 3 r s t x) (hd : 3*(r*(s*(t*x)))≤2*u)
    (he : 5*(3*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : SpanPay n (3*(r*(s*(t*x)))) b)
    (hu : a u*a v<b*modulus (3*(r*(s*(t*x))))) : TernaryFour r s t := by
  have hl : t<3*r := Nat.lt_of_not_ge fun hl=>Nat.not_lt_of_ge
    (h.span_far threePrime hr hs hx hi hj hl (by decide) hc hd he hn hw) hu
  have hh : t≤r*(s*x) := by
    have ha := Nat.le_mul_of_pos_right s hx
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_lt hl) (Nat.mul_le_mul_right _ (by omega))
  have ha := Nat.mul_le_mul_right (r*(s*x)) hh
  rw [show t*(r*(s*x))=r*(s*(t*x)) by ac_rfl] at ha
  have hb := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s
    (Nat.le_mul_of_pos_left x (by omega : 0<t)))
  have hf := hw.1.1 (r*(s*x)) (by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_mul_mul_comm 2]
    exact Nat.le_trans (Nat.mul_le_mul (by decide : 3≤2*2) ha)
      (Nat.le_mul_of_pos_right _ (by omega))) (by omega)
  by_contra ho
  have h₁ := lane_small_prime hr hi
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime ht (by omega)
  unfold TernaryFour at ho
  obtain ⟨k,m,hm⟩ := ternary_fit (by omega : 7≤r) hj hk (by omega)
  exact Nat.not_lt_of_ge (h.ternary_cost (by omega) (by omega) (by omega) hx hd hn he hc hm hf) hu

theorem ternary_four_uniform (b k : Nat) :
    ∃ w, ∀ n r s t x u v, Prior n → IsPrime r → IsPrime s → IsPrime t →
      0<x → 3<r → r<s → s<t → SpanSupport 3 r s t x →
      w≤3*(r*(s*(t*x))) → 3*(r*(s*(t*x)))≤2*u → 5*(3*(r*(s*(t*x))))≤6*v → v<n →
      a u*a v<b*(3*(r*(s*(t*x))))^k*modulus (3*(r*(s*(t*x)))) → TernaryFour r s t := by
  obtain ⟨w,hw⟩ := span_pay_uniform b k
  exact ⟨w,fun n r s t x u v h hr hs ht hx hi hj hk hc hh hd he hn=>
    h.ternary_four hr hs ht hx hi hj hk hc hd he hn (hw n _ h hh)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_four
#print axioms A211384Rounding.ternary_four_uniform
