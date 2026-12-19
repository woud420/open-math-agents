import A211384Track22FiniteEndThirdClose
import A211384Track22FiniteEndThirdFifteen

/-!
# A doubled term at a squarefree base with three prime factors
-/
namespace A211384Rounding

variable {q r s t n : Nat}

theorem Prior.end_binary_product (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hi : r<s) (hj : s<t) (hn : r*(s*t)<n)
    (hh : 2*a (r*(s*t)-1)<a (r*(s*t))) :
    Q 2 (s*t)*Q 2 (r*t)*Q 2 (r*s)*6 ≤ a (r*(s*t)-1) := by
  have ho := odd_prime_not_even hr hl
  have ho' := odd_prime_not_even hs (by omega)
  by_cases hb : 7≤s
  · by_cases hc : 15≤r ∨ 11≤r ∧ 6*r≤5*s ∨ 7≤r ∧ 2*r≤s ∨ 6*r≤s
    · exact h.end_binary_separated hl hi hj hn hc
    have hu : r*s≤145 := by
      by_cases hg : 11≤r
      · have hm : s≠15 := by intro h15;subst s;have := hs.factors 3 ⟨5,rfl⟩;omega
        have hp : r=11 ∧ s=13 := by omega
        rw [hp.1,hp.2]
        decide
      by_cases hd : 7≤r
      · have hs₉ : r≠9 := by intro h9;subst r;have := hr.factors 3 ⟨3,rfl⟩;omega
        have := Nat.mul_le_mul (by omega : r≤7) (by omega : s≤13)
        omega
      have := Nat.mul_le_mul (by omega : r≤5) (by omega : s≤29)
      omega
    exact h.end_binary_close hr hs hl hi hj hn hu hb
  have hr₃ : r=3 := by omega
  have hs₅ : s=5 := by omega
  subst r s
  exact end_binary_fifteen ht hj hh

theorem Prior.end_binary_squarefree (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hi : r<s) (hj : s<t) (hn : r*(s*t)<n)
    (hh : 2*a (r*(s*t)-1)<a (r*(s*t))) (hm : a (2*(r*(s*t)))=modulus (2*(r*(s*t)))) :
    6*Q 2 (r*(s*t))≤a (r*(s*t)-1) := by
  have hl := hr.large
  by_cases he : r=2
  · subst r
    exact h.end_binary_even hs ht hi hj hn hm
  have hd := end_binary_fee hr hs ht hm
  rw [if_neg he] at hd
  rw [Nat.mul_comm 6]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hd)
    (h.end_binary_product hr hs ht (by omega) hi hj hn hh)

theorem Peak.end_binary_squarefree (h : Peak 2 q (r*(s*t))) (hr : IsPrime r)
    (hs : IsPrime s) (ht : IsPrime t) (hi : r<s) (hj : s<t) (hz : 26≤r*(s*t))
    (ha : (test 2 q (r*(s*t))).oneSided (a (r*(s*t)-1)+2))
    (hf : (test 2 q (r*(s*t))).fits (a (r*(s*t)-1)+2)) :
    JumpAlternative 2 q (r*(s*t)) ∧ 6*Q 2 (r*(s*t))≤a (r*(s*t)-1) := by
  have hq := h.pair.right.large
  have hd := h.step_required (by omega) (by omega) ha hf
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<r*(s*t))
  have hy := h.before.end_binary_squarefree hr hs ht hi hj hn hd.1
    (reset_large (by omega) hd.2.1)
  have hg : G 2 q (r*(s*t))≤Q 2 (r*(s*t)) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  exact ⟨h.binary_alternative hz ha hf (by omega),hy⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.end_binary_product
#print axioms A211384Rounding.Prior.end_binary_squarefree
#print axioms A211384Rounding.Peak.end_binary_squarefree
