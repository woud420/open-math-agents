import A211384Track22FiniteSpanBucketStep
import A211384Track22FiniteFiveMin
import A211384Track22FiniteEndThirdCover

/-!
# Doubled deletion denominators after two greedy resets
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanDoubleCost (p w i j k m : Nat) :=
  (Q p (2*i)*Q p (2*j)*Q p (2*k)*Q p (2*m))*a (2*w)

theorem span_double_cost {i j : Nat}
    (hp : IsPrime p) (hw : 0<w) (hl : p*w=d)
    (hi : 0< i) (hj : 0<j) (hk : 0<k) (hm : 0<m)
    (hc : ∀ y r, IsPrime r → r≠p → w=r*y → y=i ∨ y=j ∨ y=k ∨ y=m)
    (he : a d=modulus d) (hf : a (2*d)=modulus (2*d)) :
    a (2*d) ≤ SpanDoubleCost p w i j k m := by
  have hp' := hp.large
  have hd := Nat.lt_of_lt_of_le hp' (Nat.le_mul_of_pos_right _ hw)
  subst d
  have hu : ∀ t x, IsPrime t → p*w=t*x → a (2*x)∣SpanDoubleCost p w i j k m := by
    intro t x ht hx
    have ht' := ht.large
    unfold SpanDoubleCost
    by_cases ho : t=p
    · subst t
      rw [←Nat.mul_left_cancel (by omega : 0<p) hx]
      exact Nat.dvd_mul_left ..
    have htp := ht.coprime_of_not_dvd fun hd' => ho ((hp.factors t hd').resolve_left (by omega))
    obtain ⟨y,hy⟩ := htp.dvd_of_dvd_mul_left (show t∣p*w from ⟨x,hx⟩)
    rw [hy,Nat.mul_left_comm p t] at hx
    rw [←Nat.mul_left_cancel (by omega : 0<t) hx,Nat.mul_left_comm 2 p,←quot p (2*y)]
    apply Nat.mul_dvd_mul _ (divides (Nat.mul_dvd_mul_left _ ⟨t,by rw [hy,Nat.mul_comm]⟩))
    rcases hc y t ht ho hy with rfl|rfl|rfl|rfl
    · exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
        (Nat.dvd_mul_right ..)
    · exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
        (Nat.dvd_mul_right ..)
    · exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  have hv := end_cover_dvd twoPrime hd hu
  rw [multiplier,multiplier,hf,he,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul,←hf] at hv
  exact Nat.le_of_dvd (by
    unfold SpanDoubleCost
    repeat' first | apply Nat.mul_pos | apply positive | apply q_pos | omega) hv

theorem span_double_five (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u)
    (hx : 0<x) (hc : SpanFive p r s t u x) (hd : d=p*(r*(s*(t*(u*x)))))
    (he : a d=modulus d) (hf : a (2*d)=modulus (2*d)) :
    a (2*d) ≤ SpanDoubleCost p (r*(s*(t*(u*x)))) (s*(t*(u*x))) (r*(t*(u*x)))
      (r*(s*(u*x))) (r*(s*(t*x))) := by
  refine span_double_cost hp (by repeat' first | apply Nat.mul_pos | omega) hd.symm
    (by repeat' first | apply Nat.mul_pos | omega) (by repeat' first | apply Nat.mul_pos | omega)
    (by repeat' first | apply Nat.mul_pos | omega) (by repeat' first | apply Nat.mul_pos | omega)
    ?_ he hf
  intro y j hj ho hz
  rcases hc j hj ho ⟨y,hz⟩ with rfl|rfl|rfl|rfl
  · exact .inl (Nat.mul_left_cancel (by omega : 0<j) hz).symm
  · rw [Nat.mul_left_comm r j] at hz
    exact .inr (.inl (Nat.mul_left_cancel (by omega : 0<j) hz).symm)
  · rw [Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz
    exact .inr (.inr (.inl (Nat.mul_left_cancel (by omega : 0<j) hz).symm))
  rw [Nat.mul_left_comm t j,Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz
  exact .inr (.inr (.inr (Nat.mul_left_cancel (by omega : 0<j) hz).symm))

end A211384Rounding
#print axioms A211384Rounding.span_double_cost
#print axioms A211384Rounding.span_double_five
