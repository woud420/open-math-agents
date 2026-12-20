import A211384Track22FiniteSpanOuterSquare
import A211384Track22GridOdd

/-!
# Transferring a quadratic jump to every larger multiplicative interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def spanRise (x : Nat) := Q 3 ((x+2)/3)

theorem span_rise_high (hx : 26≤x) (ha : a (x-1)^2<4*a x) :
    a (x-1) < 4*spanRise x ∧ a x < 4*spanRise x^2 := by
  have ht := Nat.mul_le_mul_left (spanRise x)
    (term_mono (by omega : (x+2)/3≤x-1))
  rw [spanRise,quot] at ht
  have hu : a x≤spanRise x*a (x-1) :=
    Nat.le_trans (term_mono (by omega : x≤3*((x+2)/3))) ht
  have hv := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ hu)
  rw [Nat.pow_two,←Nat.mul_assoc] at hv
  have hw := Nat.lt_of_mul_lt_mul_right hv
  refine ⟨hw,Nat.lt_of_le_of_lt hu ?_⟩
  rw [Nat.pow_two,Nat.mul_left_comm 4]
  exact Nat.mul_lt_mul_of_pos_left hw (q_pos (by decide) (by omega))

theorem Prior.span_rise_repeat (h : Prior n) (ht : 1<t) (hc : 0<c)
    (hn : 3^m*(c*t)<n) : Q 3 t^m*a (c*t)≤a (3^m*(c*t)) := by
  induction m with
  | zero => rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  | succ m ih =>
    rw [@Nat.pow_succ' 3 m,Nat.mul_assoc 3] at hn
    rw [Nat.pow_succ',@Nat.pow_succ' 3 m,Nat.mul_assoc 3,Nat.mul_assoc]
    have h₁ := ih (by omega)
    have h₂ := h.scale threePrime ht (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=m)) hc)
      (.inl (by decide)) (by rwa [Nat.mul_assoc])
    rw [Nat.mul_assoc] at h₂
    exact Nat.le_trans (Nat.mul_le_mul h₂ h₁) (Nat.le_of_eq (quot ..))

theorem Prior.span_rise (h : Prior n) (hx : 26≤x) (hc : 0<c)
    (hu : 2*(3^m*c) < u) (hn : u*x<n) :
    spanRise x^m*a (c*x) < a (u*x) := by
  let t := (x+2)/3
  have h₁ : 1<t ∧ x≤3*t ∧ 3*t≤2*x := by unfold t;omega
  have h₂ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (3^m*c) h₁.2.2)
    (by rw [Nat.mul_left_comm _ 2,←Nat.mul_assoc 2];exact
      Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x) : 3^m*c*(2*x)<u*x)
  rw [Nat.mul_assoc,Nat.mul_left_comm c 3,←Nat.mul_assoc 3] at h₂
  have h₃ := h.span_rise_repeat h₁.1 (Nat.mul_pos (by decide) hc) (Nat.lt_trans h₂ hn)
  have h₄ := gap (Nat.le_of_lt h₂)
  apply Nat.lt_of_le_of_lt _ (by omega : a (3^m*(3*c*t)) < a (u*x))
  apply Nat.le_trans _ h₃
  apply Nat.mul_le_mul_left
  apply term_mono
  rw [Nat.mul_assoc,Nat.mul_left_comm 3 c]
  exact Nat.mul_le_mul_left _ h₁.2.1

end A211384Rounding
#print axioms A211384Rounding.span_rise_high
#print axioms A211384Rounding.Prior.span_rise_repeat
#print axioms A211384Rounding.Prior.span_rise
