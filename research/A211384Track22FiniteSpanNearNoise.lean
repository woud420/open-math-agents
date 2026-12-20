import A211384Track22FiniteSpanEvenThreeNear

/-!
# Controlling one extra quotient in the three-step estimate
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanSmall (x b : Nat) := b=1 ∨
  ∃ w, 0<w ∧ 105*w≤x ∧ b=Q 3 (140*w)

theorem SpanSmall.pay {b : Nat} (h : SpanSmall x b) (hc : SpanHalf x v) (hv : 0<v) :
    48*b≤a (140*v) := by
  rcases h with rfl|⟨w,hw,hw',rfl⟩
  · have := above (by omega : 1<140*v)
    omega
  have hi : 48≤a (140*w) := by have := above (by omega : 1<140*w);omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (by rw [quot];apply term_mono;unfold SpanHalf at hc;omega)

theorem SpanSmall.charge {b : Nat} (h : SpanSmall x b) (hi : 4*x≤m) (hx : 4≤x) :
    48*b≤a m := by
  rcases h with rfl|⟨w,hw,hw',rfl⟩
  · have := above (by omega : 1<m)
    exact Nat.le_trans (by decide : 48*1≤a 15) (term_mono (by omega))
  have hi' : 48≤a (140*w) := by have := above (by omega : 1<140*w);omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hi') (by rw [quot];exact term_mono (by omega))

theorem SpanNear.strict {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (hb : SpanSmall x b) :
    a (105*x-3)*a (28*x)<modulus d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a (140*v))
  refine Nat.lt_of_lt_of_le h.2 ?_
  rw [Nat.mul_comm 48,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hb.pay hc hv)

theorem SpanNear.odd {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (hp : Factor d p) (ho : p≠2) :
    11≤p ∧ (p=11 → x=13*v) ∧ (p=13 → x=11*v) := by
  have ha := h.1
  have hd := hp.dvd
  have h₁ := hp.prime.large
  unfold SpanHalf at hc
  have h₂ : p≠3 := by intro hf;subst p;omega
  have := lane_small_prime hp.prime (by omega)
  rcases hc with rfl|rfl
  · have : p≠5 := by intro hf;subst p;omega
    have : p≠7 := by intro hf;subst p;omega
    have : p≠11 := by intro hf;subst p;omega
    omega
  have : p≠5 := by intro hf;subst p;omega
  have : p≠7 := by intro hf;subst p;omega
  have : p≠13 := by intro hf;subst p;omega
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanSmall.pay
#print axioms A211384Rounding.SpanSmall.charge
#print axioms A211384Rounding.SpanNear.strict
#print axioms A211384Rounding.SpanNear.odd
