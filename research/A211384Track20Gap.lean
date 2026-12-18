import A211384Track20Double

/-!
# A forbidden interval at every intermediate term of a dilated block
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
variable {K F S P R A D : ℕ}

theorem gap_model (ha : 0<A) (hr : 0<R) (hk : K=R*A)
    (hy : K≤y) (hh : H=A*y) (hd : 0<D)
    (h₀ : R*H<P*(H+D)) (h₁ : P*(H+D)≤R*H+K) :
    (P=R ∧ D≤A) ∨ (P<R ∧ H<P*D ∧ A^2<D) := by
  rw [mul_add] at h₀ h₁
  have h₂ := Nat.le_mul_of_pos_left y ha
  rw [←hh] at h₂
  rcases lt_trichotomy P R with h|h|h
  · have h₃ := Nat.mul_le_mul_right H h
    rw [Nat.succ_mul] at h₃
    have h₄ := Nat.mul_le_mul_left A hy
    rw [←hh,hk,show A*(R*A)=R*A^2 by ring] at h₄
    have h₅ := Nat.mul_le_mul_right D h.le
    exact .inr ⟨h,by omega,Nat.lt_of_mul_lt_mul_left (a:=R) (by omega)⟩
  · rw [h] at h₁
    exact .inl ⟨h,Nat.le_of_mul_le_mul_left (by omega) hr⟩
  have h₃ := Nat.mul_le_mul_right H h
  rw [Nat.succ_mul] at h₃
  have := Nat.mul_pos (hr.trans h) hd
  omega

theorem gap (hr : 0<r) (ht : 0<t) (hd : 2≤d)
    (ha : A=mult t (d-1)) (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K) (hy : K≤a (d-1))
    (hu : a d=a (d-1)+1) (hi : t*(d-1)< i) (hj : i≤t*d) :
    let R := mult r (t*(d-1))
    let P := mult r i
    let D := a i-a (t*(d-1))
    (P=R ∧ D≤A ∧ (i<t*d → D<A)) ∨
      (P<R ∧ a (t*(d-1))<P*D ∧ A^2<D) := by
  intro R P D
  have hy' := pos _ (by omega : 0<d-1)
  have hh : a (t*(d-1))=A*a (d-1) := ha.symm ▸ mult_eq _ _
  have hR : 0<R := hr.trans_le (mult_lower (Nat.mul_pos ht (by omega)) _)
  have hA : 0<A := ha ▸ ht.trans_le (mult_lower (by omega) _)
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left hi hr)
  have h₁ := increasing.monotone (Nat.mul_le_mul_left r hj)
  have h₂ := mult_eq (r*t) d
  rw [←hk,he,hu,mul_add,mul_one] at h₂
  rw [mul_assoc,mul_assoc r t (d-1)] at he
  rw [mul_assoc] at h₂
  have h₃ : a (r*(t*(d-1)))=R*a (t*(d-1)) := mult_eq _ _
  have h₄ : K=R*A := by
    apply Nat.eq_of_mul_eq_mul_right hy'
    rw [mul_assoc R,←hh,←h₃];omega
  have h₅ := increasing hi
  have h₆ : P*(a (t*(d-1))+D)=a (r*i) := by
    rw [show a (t*(d-1))+D=a i by unfold D;omega];exact (mult_eq ..).symm
  have h₇ := gap_model hA hR h₄ hy hh (Nat.sub_pos_of_lt h₅)
    (P:=P) (by rw [h₆];omega) (by rw [h₆];omega)
  rcases h₇ with ⟨h,h'⟩|h
  · refine .inl ⟨h,h',fun hlt => lt_of_le_of_ne h' ?_⟩
    intro heq
    have := increasing (Nat.mul_lt_mul_of_pos_left hlt hr)
    rw [h,heq,mul_add] at h₆
    omega
  exact .inr h

end A211384Track20
#print axioms A211384Track20.gap_model
#print axioms A211384Track20.gap
