import A211384Track22FiniteSpanEvenCorner

/-!
# A common multiple for two consecutive binary resets, centered at three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanThreeRest (x v b : Nat) :=
  ∀ y j, IsPrime j → j≠2 → j≠3 → 35*x=j*y →
    y=7*x ∨ y=5*x ∨ y=35*v ∨ Q 3 (4*y)∣b

def spanThreeCover (x v b : Nat) :=
  a (140*x)*Q 3 (28*x)*Q 3 (20*x)*Q 3 (140*v)*b

theorem SpanThreeRest.dvd {b : Nat} (h : SpanThreeRest x v b)
    (hj : IsPrime p) (ho : p≠2) (he : 105*x=p*y) :
    a (4*y) ∣ spanThreeCover x v b := by
  have hp := hj.large
  have hy : p∣3*(35*x) := ⟨y,by omega⟩
  by_cases hv : p=3
  · subst p
    rw [show 4*y=140*x by omega]
    unfold spanThreeCover
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)))
  obtain ⟨j,hj'⟩ := (hj.coprime_of_not_dvd (by
    intro hd
    rcases threePrime.factors _ hd with h|h <;> omega)).dvd_of_dvd_mul_left hy
  have he' : y=3*j := Nat.mul_left_cancel (by omega : 0<p) (by
    rw [Nat.mul_left_comm];omega)
  rw [he',Nat.mul_left_comm,←quot 3 (4*j)]
  have hd : a (4*j)∣a (140*x) := divides ⟨p,by rw [Nat.mul_assoc,Nat.mul_comm j p];omega⟩
  unfold spanThreeCover
  rw [Nat.mul_comm (Q ..),Nat.mul_assoc (a (140*x)),Nat.mul_assoc (a (140*x)),Nat.mul_assoc (a (140*x))]
  apply Nat.mul_dvd_mul hd
  rcases h j p hj ho hv hj' with rfl|rfl|rfl|hh
  · rw [show 4*(7*x)=28*x by omega]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_mul_right ..))
  · rw [show 4*(5*x)=20*x by omega]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_mul_right ..))
  · rw [show 4*(35*v)=140*v by omega]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  exact Nat.dvd_trans hh (Nat.dvd_mul_left ..)

theorem SpanThreeRest.first {b c : Nat} (h : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hc : a (105*x)∣c*spanThreeCover x v b) :
    a (420*x)∣c*spanThreeCover x v b := by
  rw [hf]
  apply (part_spec ..).mpr
  intro i _ hl hd
  by_cases ho : i∣210*x
  · apply Nat.dvd_trans (divides ho)
    rw [he]
    apply (part_spec ..).mpr
    intro j _ hj hj'
    by_cases hm : j∣105*x
    · exact Nat.dvd_trans (divides hm) hc
    obtain ⟨p,y,hp,hp',hy,hy'⟩ := side_delete twoPrime
      (by omega : j<2*(105*x)) (by rwa [show 2*(105*x)=210*x by omega]) hm
    exact Nat.dvd_trans (divides (Nat.dvd_trans hy' (by
      rw [show 4*y=2*(2*y) by omega];exact Nat.dvd_mul_left ..)))
      (Nat.dvd_trans (h.dvd hp hp' hy) (Nat.dvd_mul_left ..))
  obtain ⟨p,y,hp,hp',hy,hy'⟩ := side_delete twoPrime
    (by omega : i<2*(210*x)) (by rwa [show 2*(210*x)=420*x by omega]) ho
  obtain ⟨j,hj⟩ := (hp.coprime_of_not_dvd (by
    intro h₁
    rcases twoPrime.factors _ h₁ with h₂|h₂ <;> have := hp.large <;> omega)).dvd_of_dvd_mul_left
      (show p∣2*(105*x) from ⟨y,by omega⟩)
  have hv : y=2*j := Nat.mul_left_cancel (Nat.lt_trans (by decide) hp.large)
    (by rw [Nat.mul_left_comm];omega)
  rw [hv,show 2*(2*j)=4*j by omega] at hy'
  exact Nat.dvd_trans (divides hy') (Nat.dvd_trans (h.dvd hp hp' hj) (Nat.dvd_mul_left ..))

end A211384Rounding
#print axioms A211384Rounding.SpanThreeRest.dvd
#print axioms A211384Rounding.SpanThreeRest.first
