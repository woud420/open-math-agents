import A211384Track22FiniteSpanDoubleSix

/-!
# The five-prime quotient cost of two consecutive binary resets
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanEvenCover (p r s t u x : Nat) :=
  ∀ j, IsPrime j → j≠2 → j∣x → j=p ∨ j=r ∨ j=s ∨ j=t ∨ j=u

theorem SpanEvenCover.double (h : SpanEvenCover p r s t u x) :
    SpanEvenCover p r s t u (2*x) := by
  intro j hj ho hd
  exact h j hj ho ((hj.coprime_of_not_dvd (by
    intro he
    have := Nat.le_of_dvd (by decide : 0<2) he
    have := hj.large
    omega)).dvd_of_dvd_mul_left hd)

theorem SpanEvenCover.cost (h : SpanEvenCover p r s t u x) {i j : Nat}
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (he : a (2*x)=modulus (2*x)) :
    Q 2 x≤Q 2 i*Q 2 j*Q 2 k*Q 2 m*Q 2 v := by
  have h₁ := Nat.pos_of_mul_pos_left (hi ▸ hx : 0<p*i)
  have h₂ := Nat.pos_of_mul_pos_left (hj ▸ hx : 0<r*j)
  have h₃ := Nat.pos_of_mul_pos_left (hk ▸ hx : 0<s*k)
  have h₄ := Nat.pos_of_mul_pos_left (hm ▸ hx : 0<t*m)
  have h₅ := Nat.pos_of_mul_pos_left (hv ▸ hx : 0<u*v)
  apply Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega)
  rw [reset_quotient he]
  apply Classical.byContradiction
  intro hh
  obtain ⟨d,y,hd,ho,hz,hn⟩ := factor_missing twoPrime hx hh
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases h d hd ho ⟨y,hz⟩ with rfl|rfl|rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hi.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hj.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hk.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hm.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [←Nat.mul_left_cancel (by omega : 0<d) (hv.symm.trans hz)]
  exact Nat.dvd_mul_left ..

theorem SpanEvenCover.consecutive (h : SpanEvenCover p r s t u x) {i j : Nat}
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x))) :
    a (2*(2*x))*(a i*a j*a k*a m*a v) ≤
    a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)*a (4*v)) := by
  have ha := h.cost hp hr hs ht hu hx hi hj hk hm hv he
  have hb := h.double.cost hp hr hs ht hu (by omega) (i:=2*i) (j:=2*j) (k:=2*k)
    (m:=2*m) (v:=2*v)
    (by rw [hi,Nat.mul_left_comm]) (by rw [hj,Nat.mul_left_comm])
    (by rw [hk,Nat.mul_left_comm]) (by rw [hm,Nat.mul_left_comm])
    (by rw [hv,Nat.mul_left_comm]) hf
  rw [←quot 2 (2*x),←quot 2 x,show 4*i=2*(2*i) by omega,show 4*j=2*(2*j) by omega,
    show 4*k=2*(2*k) by omega,show 4*m=2*(2*m) by omega,show 4*v=2*(2*v) by omega,
    ←quot 2 (2*i),←quot 2 (2*j),←quot 2 (2*k),←quot 2 (2*m),←quot 2 (2*v),
    ←quot 2 i,←quot 2 j,←quot 2 k,←quot 2 m,←quot 2 v]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a x*(a i*a j*a k*a m*a v)) (Nat.mul_le_mul ha hb))
    (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.SpanEvenCover.double
#print axioms A211384Rounding.SpanEvenCover.cost
#print axioms A211384Rounding.SpanEvenCover.consecutive
