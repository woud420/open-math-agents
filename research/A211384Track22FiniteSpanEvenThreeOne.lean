import A211384Track22FiniteSpanEvenThreeRoot

/-!
# An optional fifth prime in the deletion cover
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanThreeRest.four (h : FourOddSupport 3 5 7 t (210*x))
    (he : x=t*v) : SpanThreeRest x v 1 := by
  intro y j hj ho hn hd
  have hi : j∣210*x := Nat.dvd_trans (show j∣35*x from ⟨y,hd⟩) ⟨6,by omega⟩
  rcases h j hj ho hi with h₁|h₁|h₁|h₁
  · omega
  · subst j;exact .inl (by omega)
  · subst j;exact .inr (.inl (by omega))
  subst j
  exact .inr (.inr (.inl (Nat.mul_left_cancel (by have := hj.large;omega : 0<t)
    (by rw [Nat.mul_left_comm,←he,hd]))))

theorem SpanThreeRest.five (h : SpanEvenCover 3 5 7 t u (105*x))
    (he : x=t*v) (hf : x=u*w) : SpanThreeRest x v (Q 3 (140*w)) := by
  intro y j hj ho hn hd
  have hi : j∣105*x := Nat.dvd_trans (show j∣35*x from ⟨y,hd⟩) ⟨3,by omega⟩
  rcases h j hj ho hi with h₁|h₁|h₁|h₁|h₁
  · omega
  · subst j;exact .inl (by omega)
  · subst j;exact .inr (.inl (by omega))
  · subst j
    exact .inr (.inr (.inl (Nat.mul_left_cancel (by have := hj.large;omega : 0<t)
      (by rw [Nat.mul_left_comm,←he,hd]))))
  subst j
  have hv := Nat.mul_left_cancel (by have := hj.large;omega : 0<u)
    (show u*y=u*(35*w) by rw [Nat.mul_left_comm,←hf,hd])
  exact .inr (.inr (.inr (by rw [show 4*y=140*w by omega])))

theorem SpanThreeRest.second {b : Nat} (h : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x)) :
    a (420*x)*a (35*x)∣a (105*x)*spanThreeCover x v b := by
  have hd : a (35*x)∣spanThreeCover x v b := by
    unfold spanThreeCover
    exact Nat.dvd_trans (divides (show 35*x∣140*x from ⟨4,by omega⟩))
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))))
  have hj := h.first (c:=Q 3 (35*x)) he hf (by
    rw [show 105*x=3*(35*x) by omega,←quot 3 (35*x)]
    exact Nat.mul_dvd_mul_left _ hd)
  rw [show 105*x=3*(35*x) by omega,←quot 3 (35*x),Nat.mul_right_comm]
  exact Nat.mul_dvd_mul_right hj _

end A211384Rounding
#print axioms A211384Rounding.SpanThreeRest.four
#print axioms A211384Rounding.SpanThreeRest.five
#print axioms A211384Rounding.SpanThreeRest.second
