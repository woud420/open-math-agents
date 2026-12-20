import A211384Track22FiniteNearLimit
import A211384Track22FiniteHalfBranch

/-!
# The binary large-slot test below 19795230
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.near_limit (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬FiveOdd z) :
    19795230≤z ∧ ∃ d, (d=z/2-1 ∨ d=z/2-2) ∧ FiveOdd d ∧ 9897613≤d := by
  have hu := (h.binary_odd_high hz hs hf hh).2
  obtain ⟨he,hf',_⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨_,t,v,i,ht,hv,rfl,hc,_⟩ := (h.odd_window hz hs hf hh).resolve_left ho
  have hn := Nat.le_mul_of_pos_left (210*(t*v)) (by have := h.pair.right.large;omega : 0<2*q)
  rw [show 2*(210*(t*v))=420*(t*v) by omega] at hf' hu
  have ha := h.before.span_three_four ht (by omega : 0<v) hn hc rfl he hf' hu
  obtain ⟨hl,_,_,_,_,d,hd,hd',_⟩ := h.before.span_near_minimum
    (by omega : 0<v) hn (.inl rfl) ha
  have hb := hd.limit hl (by omega) hd'
  exact ⟨hb.2,d,by have := hd.1;omega,hd',hb.1⟩

theorem Peak.earlier_near_limit (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬FiveOdd z) (ht : z<19795230) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_lt_of_ge (h.near_limit hz hs hf hh ho).1 ht

end A211384Rounding
#print axioms A211384Rounding.Peak.near_limit
#print axioms A211384Rounding.Peak.earlier_near_limit
