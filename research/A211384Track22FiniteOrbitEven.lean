import A211384Track22FiniteOrbitDirectPartial
import A211384Track22OrbitEvenUnified

/-!
# Strict inequalities for all nontrivial divisors of the half index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_even_decrease (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (ht : d=r*t) (hr : 1<r) (hr' : r=2 ∨ ¬2∣r)
    (hg : Q r (t*x)<Q r (p-1))
    (hf : Q p (p-1)<Q p x+a p ∨ Q d (p*x)≤Q d ((p+1)*x) ∨
      (Q d (p*x)-Q d x)*a (p*x)<a p*a (p-1)) :
    ∃ u v z : ℕ, u.Prime ∧ v.Prime ∧ (u≠2 ∨ v≠2) ∧
      1<z ∧ u*v*z<p*p ∧
      OMA.S_oeis_a211384.a (u*(v*z))/OMA.S_oeis_a211384.a (v*z) <
        OMA.S_oeis_a211384.a (u*z)/OMA.S_oeis_a211384.a z := by
  apply prior_iff.mp
  intro h
  obtain ⟨h₁,h₂,h₃⟩ := h.orbit_even_scale hp hd hx he hs hw ht hr hr' hg
  omega

theorem Prior.orbit_even_all (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hg : Q 2 j < Q 2 (2*j)) (hx : 1<x) (ht : x ∣ j) :
    Q p x + a p ≤ Q p (p-1) ∧
      Q ((p-1)/x) ((p+1)*x) < Q ((p-1)/x) (p*x) := by
  obtain ⟨t,ht⟩ := ht
  rw [Nat.mul_comm] at ht
  have hi : 0<t := Nat.pos_of_mul_pos_right (by omega : 0<t*x)
  have hd : 2*t*x=p-1 := by rw [Nat.mul_assoc,←ht];omega
  rw [←hd,Nat.mul_div_cancel _ (by omega : 0<x)]
  rw [show 2*j=p-1 by omega,ht] at hg
  have ha := h.orbit_even_scale hp (by omega : 1<2*t) hx hd hs hw rfl
    (by decide : 1<2) (.inl rfl) hg
  rw [hd]
  exact ⟨ha.1,ha.2.1⟩

theorem orbit_even_square_decrease (hp : IsPrime p)
    (hj : 1<j) (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hg : Q 2 j < Q 2 (p-1))
    (hf : a (p*p)<a (p-1)*a p+Q 2 j*a (p*j)+a p) :
    ∃ u v z : ℕ, u.Prime ∧ v.Prime ∧ (u≠2 ∨ v≠2) ∧
      1<z ∧ u*v*z<p*p ∧
      OMA.S_oeis_a211384.a (u*(v*z))/OMA.S_oeis_a211384.a (v*z) <
        OMA.S_oeis_a211384.a (u*z)/OMA.S_oeis_a211384.a z := by
  apply prior_iff.mp
  intro h
  obtain ⟨_,_,_,hh⟩ := h.orbit_even_unified hp hj he hs hg
  exact Nat.not_lt_of_ge hh hf

end A211384Rounding
#print axioms A211384Rounding.orbit_even_decrease
#print axioms A211384Rounding.Prior.orbit_even_all
#print axioms A211384Rounding.orbit_even_square_decrease
