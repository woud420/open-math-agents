import A211384Track22FiniteSquareDilationTwin

/-!
# A square-successor exception for low doubling quotients near jumps
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


def DilationReset (r b y : ℕ) :=
  r*a (y-1)<a y ∧ a y=modulus y ∧ Q 2 y≤b*r^3 ∧ ThreeDistinct y ∧
  DilationSeparated y ∧ (JointSparse y ∨ (¬2∣y ∧ ∃ t, y+1=t^2))

theorem DilationSmall.reset (hc : DilationSmall k H (b*r^3)) (h : Prior n)
    (hr : 2≤r) (hx : 2*dilationStart k H^2+4≤x) (hn : 2*x<n) (hb : Q 2 x≤b) :
    ∃ y, x-4<y ∧ y≤x ∧ a x≤r^3*a y ∧ DilationReset r b y := by
  obtain ⟨y,ha,he,hj,hm,hu,hb',ht⟩ := hc.jump h hr (by omega) hn hb
  exact ⟨y,ha,he,hu,hj,hm,hb',ht,hc.separate h (by omega) (by omega) hb' ht,
    hc.twin_or_sparse h (by omega) (by omega) hb'⟩

theorem DilationSmall.reset_off_square (hc : DilationSmall k H (b*r^3)) (h : Prior n)
    (hr : 2≤r) (hx : 2*dilationStart k H^2+4≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (hi : ∀ t, t^2≤x-3 ∨ x+1<t^2) :
    ∃ y, x-4<y ∧ y≤x ∧ a x≤r^3*a y ∧ DilationReset r b y ∧ JointSparse y := by
  obtain ⟨y,ha,he,hu,ht⟩ := hc.reset h hr hx hn hb
  refine ⟨y,ha,he,hu,ht,?_⟩
  rcases ht.2.2.2.2.2 with hl|⟨_,t,hh⟩
  · exact hl
  have := hi t
  omega

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.reset
#print axioms A211384Rounding.DilationSmall.reset_off_square
