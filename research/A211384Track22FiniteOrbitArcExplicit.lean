import A211384Track22FiniteOrbitArc
import A211384Track22OrbitArcLong
import A211384Track22FiniteSquareBinaryHeightBox

/-!
# A strict fall with an explicit cutoff for every complementary factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_explicit (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hl : 48≤d) (ht : 12*2^(binaryHeight (Q 12 x)+2) ≤ p*(p-1)) :
    Q d ((p+1)*x)<Q d (p*x) ∧
    a (p*x)+a (p-1) ≤ Q d ((p+1)*x)*(a ((p+1)*x)-a (p*x)) := by
  obtain ⟨_,hh,hg⟩ := orbit_arc_factor hp hd hx he hs hw
  have ha : Q d ((p+1)*x)<Q d (p*x) := by
    apply Nat.lt_of_not_ge
    intro he'
    obtain ⟨i,_,h₁,h₂,_,h₃⟩ := h.orbit_arc_long hp hd hx he hs hw (Nat.le_antisymm he' hh) hl
    have := Nat.mul_le_mul_left p (Nat.sub_le p 1)
    exact Nat.not_lt_of_ge (h₃ i le_rfl (by omega))
      (h.height_quotient (by decide) (by omega) (by omega))
  rw [hg,quot d x,he]
  exact ⟨ha,Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt ha)) _⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_explicit
