import A211384Track22OrbitEvenWide

/-!
# From one subfactor to strict loss at the full scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_even_scale (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (ht : d=r*t) (hr : 1<r) (hr' : r=2 ∨ ¬2∣r)
    (hg : Q r (t*x)<Q r (p-1)) :
    Q p x + a p ≤ Q p (p-1) ∧ Q d ((p+1)*x)<Q d (p*x) ∧
    a p*a (p-1) ≤ (Q d (p*x)-Q d x)*a (p*x) := by
  have hi := lt_index hd (by omega : 0<x)
  have hh : r=2 → 2∣(p-1)/2 → a (p*p-1)<a (p*(p-1))+a (p*((p-1)/2)) := by
    intro _ _
    have h₀ := Nat.le_mul_of_pos_right p (by omega : 0<(p-1)/2)
    have := term_mono h₀
    omega
  have hu := h.orbit_even_wide hp hd hx he hh ht hr hr' hg
  have ha := positive (by omega : 0<p)
  refine ⟨hu,Nat.lt_of_le_of_ne (orbit_arc_factor hp hd hx he hs hw).2.1 ?_,?_⟩
  · intro hh'
    have := (h.orbit_arc_row hp hd hx he hs hw hh'.symm).2.2
    omega
  have hl := Nat.mul_le_mul_right (a (p-1)) hu
  rw [Nat.add_mul,quot p (p-1)] at hl
  rw [Nat.sub_mul,quot,Nat.mul_left_comm d p,he,←quot p x,Nat.mul_left_comm (Q d x),quot,he]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_even_scale
