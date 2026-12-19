import A211384Track22FiniteEndThirdLast
import A211384Track22InterpTinyLower

/-!
# When 3 occurs both in the base and in the pair
-/
namespace A211384Rounding

variable {t : Nat}

theorem Peak.end_third_three (h : Peak 2 3 (2*(3*t))) (ht : IsPrime t)
    (hj : JumpThree 2 3 (2*(3*t))) :
    Q 2 (3*t)=Q 2 t ∧
    (Q 2 (3*(3*t))=Q 2 (3*t) ∨ (G 2 3 (3*t)=1 ∧ H 2 3 (3*t)=2 ∧
      Q 2 (3*(3*t))=2*Q 2 (3*t))) := by
  have ht' := ht.large
  have hf := end_triple_face twoPrime threePrime ht (by decide)
    (by decide +kernel) (reset_large (by omega) hj.1)
  refine ⟨(hf.tie h.before twoPrime threePrime (by decide) ht' (by omega)).2.2.1,?_⟩
  have hl := h.before 2 3 (3*t) h.pair (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le hl with hl|hl
  · exact .inl hl.symm
  have hd := h.end_pair_required twoPrime threePrime (by omega) hj
  rw [lowerCharges_prime ht,
    show multiplier (2*3)*multiplier (3*(2*3))=2 by decide +kernel] at hd
  have hh := Nat.le_of_dvd (by decide : 0<2) hd
  have hg : 0<G 2 3 (3*t) := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) (by omega))
  have he := delete_quot (by decide : 1<2) (by decide : 1<3) (by omega : 1<3*t)
  have ha : deleted 2 3 (3*t)*G 2 3 (3*t)=Q 2 (3*t) := residual_mul ..
  rw [←he,←ha] at hl
  have := Nat.lt_of_mul_lt_mul_left hl
  refine .inr ⟨by omega,by omega,?_⟩
  rw [←he,←ha,show H 2 3 (3*t)=2 by omega,show G 2 3 (3*t)=1 by omega,Nat.mul_one,
    Nat.mul_comm]

theorem Peak.end_three_case (h : Peak 2 3 (2*(3*t))) (ht : IsPrime t)
    (hj : JumpThree 2 3 (2*(3*t)))
    (hu : Q 2 (3*(2*(3*t)))*a (2*(3*t)-1)<a (2*(3*t))) :
    Q 2 (3*t)=Q 2 t ∧ G 2 3 (3*t)=1 ∧ H 2 3 (3*t)=2 ∧
      Q 2 (3*(3*t))=2*Q 2 t ∧ Q 2 (2*(3*t))<2*Q 2 t ∧
      a (3*(2*(3*t)-1))<2*Q 2 t*a (2*(3*t)) := by
  have ht' := ht.large
  obtain ⟨he,hg|⟨hg,hh,hi⟩⟩ := h.end_third_three ht hj
  · exact False.elim (Nat.not_lt_of_ge (h.before.interp_tiny_lower (by decide)
      (by decide) (by decide) ht' he hg (.inl rfl)) hu)
  rw [he] at hi
  refine ⟨he,hg,hh,hi,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro hd
    have := h.end_last (b:=1) (c:=1) (by omega) (by omega)
    rw [Nat.one_mul,Nat.one_mul] at this
    omega
  apply Nat.lt_of_not_ge
  intro hd
  have := h.end_last_price (b:=1) (c:=1) (by omega) (by rwa [Nat.one_mul,Nat.one_mul,hi])
  rw [Nat.one_mul,Nat.one_mul] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.end_third_three
#print axioms A211384Rounding.Peak.end_three_case
