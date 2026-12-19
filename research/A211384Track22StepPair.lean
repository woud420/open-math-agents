import A211384Track22StepSpan

/-!
# Two separated intervals below a possible surviving two-prime base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def TwoSpans (z : Nat) :=
  ∃ r t x, IsPrime r ∧ IsPrime t ∧ r<t ∧ 1<x ∧ z=r*(t*x) ∧
    G r t x=1 ∧ H r t x=1 ∧ Q r (t*x)=Q r x ∧ Q t (r*x)=Q t x ∧
    2*a ((r-1)*x)<a (r*x) ∧
    2*a ((t-2)*x)<a (t*x) ∧ (r≠2 → 2*a ((t-1)*x)<a (t*x))

theorem Prior.step_pair (h : Prior n) (hz : 3≤z) (hn : z<n)
    (hh : 2*a (z-1)<a z) (he : ¬ThreeDistinct z) : TwoSpans z := by
  obtain ⟨r,t,x,hr,ht,hl,hx,hz',hg,hu,hv,hw⟩ := h.step_tie hz hn hh he
  subst z
  have hp := hr.large
  refine ⟨r,t,x,hr,ht,hl,hx,rfl,hg,hu,hv,hw,h.step_neighbor hr ht hx hn hv hh (by omega),?_⟩
  rw [Nat.mul_left_comm r t] at hn hh
  have ho := odd_prime_not_even ht (by omega)
  exact ⟨h.step_span hr hx hn hw hh (j:=t-2) (by omega) (by omega) (.inl (by omega)),
    h.step_neighbor ht hr hx hn hw hh⟩

theorem Peak.step_nopair (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (he : ¬ThreeDistinct z) : TwoSpans z := by
  have hn := lt_index (show 1<p*q from Nat.lt_of_lt_of_le h.pair.left.large
    (Nat.le_mul_of_pos_right _ (by have := h.pair.right.large;omega))) (by omega : 0<z)
  exact h.before.step_pair (by omega) hn (h.step_strict hz hb hs hf) he

end A211384Rounding
#print axioms A211384Rounding.Prior.step_pair
#print axioms A211384Rounding.Peak.step_nopair
