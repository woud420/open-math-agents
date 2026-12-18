import A211384Track20Second

/-!
# A large increase strictly before the last step in every nested interval
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {K F S P R A : ℕ}

/-- Both strict drops matter. The earlier one alone forces a growth budget
that is quadratic in the quotient at the left endpoint. -/
theorem interior (hr : 2≤r) (ht : 2≤t) (hd : 26≤d)
    (hf : F=mult r (t*d)) (ha : A=mult t (d-1))
    (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K)
    (hy : K≤a (d-1))
    (hw : a (r*(t*d)) = a (r*(t*d-1))+F)
    (hm : ¬Bad (t*d)) (hu : a d=a (d-1)+1) :
    let R := mult r (t*(d-1))
    let P := mult r (t*d-1)
    let D := a (t*d-1)-a (t*(d-1))
    K=R*A ∧ F<P ∧ P<R ∧
      K+A*a (d-1)≤P*D+F ∧ A^2+A≤D := by
  intro R P D
  have h₀ := nested hr ht hd hf rfl hk he hy
    (by have := (exact_factor (by omega) (by omega) (by omega) hf rfl hk).2.1;omega) hm
  have h₁ := second_drop hr ht hd hf hk he hy hw hm hu
  have hP : F<P := h₁.1
  have hR : P<R := h₁.2.1
  have h₂ : K=R*A := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    have h₃ := mult_eq (r*t) d
    rw [←hk,he,hu,mul_add,mul_one] at h₃
    unfold R
    rw [ha,mul_assoc (mult _ _),←mult_eq,←mult_eq,←mul_assoc]
    omega
  have h₃ : P*D+F=K+(R-P)*a (t*(d-1)) := by
    have h := h₀.2.2.1
    rw [hw,Nat.add_sub_cancel_left] at h
    exact h
  have h₄ : K+A*a (d-1)≤P*D+F := by
    rw [h₃,ha,←mult_eq]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
  refine ⟨h₂,hP,hR,h₄,?_⟩
  have h₅ := Nat.mul_le_mul_left A hy
  have h₆ : R*(A^2+A)=K+A*K := by rw [h₂];ring
  by_contra! h
  have h₇ := Nat.mul_le_mul_left R h
  rw [Nat.mul_succ,h₆] at h₇
  have := Nat.mul_le_mul_right D hR.le
  omega

end A211384Track20
#print axioms A211384Track20.interior
