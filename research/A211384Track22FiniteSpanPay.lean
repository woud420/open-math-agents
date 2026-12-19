import A211384Track22FiniteSpanBridge
import A211384Track22FiniteRatioObstruction

/-!
# Polynomial payments at a sixth root of the earlier index
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanPay (n d w : Nat) :=
  RatioPay n d w ∧ ∀ v, d≤v^6 → v<n → w≤a v

theorem span_pay_uniform (w k : Nat) :
    ∃ m, ∀ n d, Prior n → m≤d → SpanPay n d (w*d^k) := by
  obtain ⟨m,hm⟩ := ratio_pay_uniform w k
  obtain ⟨l,hl⟩ := prior_ratio_large w (6*k)
  refine ⟨m+l^6,fun n d h hd=>⟨hm n d h (by omega),?_⟩⟩
  intro v hv hn
  have hh : l≤v := by
    apply Nat.le_of_not_lt
    intro hh
    have ht := Nat.pow_lt_pow_left hh (by decide : (6:Nat)≠0)
    omega
  have hu := hl n v 1 h (by decide) (by omega) hn
  rw [show a 1=1 by decide,Nat.mul_one,one_pow,Nat.one_mul, Nat.pow_mul] at hu
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv k)) hu

theorem span_pay_far (hp : 0<p) (hr : 0<r) (hs : 0<s) (hx : 0<x)
    (hi : p<r) (_hj : r<s) (ht : p*r≤t)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w) (hn : s*(t*x)<n) :
    w*Q p (r*(s*x))≤a (s*(t*x)) := by
  have hy := Nat.mul_pos hr (Nat.mul_pos hs hx)
  have hl := Nat.le_mul_of_pos_right r (Nat.mul_pos hs hx)
  have hh : p*(r*(s*x))≤s*(t*x) := by
    rw [←Nat.mul_assoc,Nat.mul_left_comm s t]
    exact Nat.mul_le_mul_right _ ht
  by_cases he : p*(r*(s*(t*x)))≤(r*(s*x))^6
  · have hv := Nat.le_mul_of_pos_left (r*(s*x)) hp
    rw [Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (hw.2 _ he (by omega)))
    rw [quot]
    exact term_mono hh
  have h₁ : (r*(s*x))^4≤t := by
    apply Nat.le_of_not_lt
    intro ht'
    apply he
    rw [show p*(r*(s*(t*x)))=p*(r*(s*x))*t by ac_rfl,
      show (r*(s*x))^6=(r*(s*x))^2*(r*(s*x))^4 by ring,Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.le_of_lt ht')
  have h₂ : p*(r*(s*x))*(p*r)^3≤t^2 := by
    have hv := Nat.pow_le_pow_left h₁ 2
    rw [show ((r*(s*x))^4)^2 = r*(s*x)*(r*(s*x))*(r*(s*x)*(r*(s*x)))^3 by ring] at hv
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
      (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) hl) 3)) hv
  have h₃ : p*(r*(s*(t*x)))*(p*(r*(s*x)))^3 ≤ (s*(t*x))^3 := by
    convert Nat.mul_le_mul_right (t*(s*x)^3) h₂ using 1 <;> ring
  have h₄ := hw.1.2 _ _ (Nat.mul_pos hp hy)
    (Nat.le_trans h₃ (Nat.pow_le_pow_left (by omega : s*(t*x)≤2*(s*(t*x))) 3)) hn
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (positive hy)) (Nat.le_of_eq (quot p (r*(s*x)))))) h₄

end A211384Rounding
#print axioms A211384Rounding.span_pay_uniform
#print axioms A211384Rounding.span_pay_far
