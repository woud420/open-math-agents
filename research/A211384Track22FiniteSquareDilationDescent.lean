import A211384Track22FiniteSquareDilationPeak

/-!
# An explicit sparse reset or descent at a binary peak
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

def DilationWitness (q z b : ℕ) :=
  ∃ x y, 2*x<2*q*z ∧ q*z≤x^2 ∧ Q 2 x≤Q 2 z ∧
    DilationLocation x y ∧ y≤x ∧ b*a (y-1)<a y ∧ a y=modulus y ∧
    Q 2 y≤b^16 ∧ ThreeDistinct y ∧ JointSparse y

theorem Peak.dilation_witness (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : DilationSmall k H (b^16)) (hr : 3≤b) (ht : a 40≤b)
    (hx : (2*(2*dilationStart k H^2+4)^2+4)^2≤q*z) (hb : Q 2 z≤b) :
    DilationWitness q z b := by
  obtain ⟨x,hn,hl,hb'⟩ := h.dilation_inside hz (by omega) hs hf
  have hm : 2*(2*dilationStart k H^2+4)^2+4≤x := by
    apply Nat.le_of_not_lt
    intro he
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_left he (by decide : 2≠0)) (Nat.le_trans hx hl)
  obtain ⟨y,hy⟩ := hc.either h.before hr ht hm hn (Nat.le_trans hb' hb)
  exact ⟨x,y,hn,hl,hb',hy⟩

theorem Peak.dilation_descent (h : Peak 2 q z) (hz : 26≤z) (hz' : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hc : DilationSmall k H (b^16)) (hr : 3≤b) (ht : a 40≤b)
    (hx : (2*(2*dilationStart k H^2+4)^2+4)^2≤q*z) (hb : Q 2 z≤b)
    (he : ¬DilationWitness q z b) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hz' fun hf=>he (h.dilation_witness hz hs hf hc hr ht hx hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.dilation_witness
#print axioms A211384Rounding.Peak.dilation_descent
