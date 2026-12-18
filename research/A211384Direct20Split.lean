import A211384Direct20Align
import A211384GrowthTripleMonotone

/-!
# Divisors of the gap in an aligned pair

Write t=rd. Suppose Q_l(t)=V and Q_(l+1)(t)=V+1 below n, with no
earlier decrease along a multiplication by an odd prime. Between ld
and (l+1)d the row Q_r must decrease, except when both aligned
identities persist at d. The two-multiple estimate excludes this
exception for small divisors of t.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple
variable {r s R L K : ℕ}

private theorem compare (hx : 0<X) (hy : X<Y) (hr : 0<R)
    (ha : X*L=R*V) (hb : Y*K=R*(V+1)) (h : X≤V ∨ Y≤V+1) :
    R≤L ∧ Y*(L-K)+R=(Y-X)*L ∧
    (K<L ∨ (X=V ∧ Y=V+1 ∧ L=R ∧ K=R)) := by
  have h₀ : X≤V := by omega
  have h₁ : R≤L :=
    Nat.le_of_mul_le_mul_left (a:=R) (b:=L) (c:=X)
      (by rw [mul_comm,ha];exact Nat.mul_le_mul_left _ h₀) hx
  have h₂ := Nat.mul_le_mul_right L hy
  rw [Nat.succ_mul] at h₂
  rw [mul_add,mul_one] at hb
  have h₃ : K≤L := Nat.le_of_mul_le_mul_left (by rw [hb];omega) (by omega : 0<Y)
  refine ⟨h₁,by rw [Nat.mul_sub,Nat.sub_mul];omega,?_⟩
  rcases h₃.eq_or_lt with h₄|h₄
  · subst K
    have h₅ : L=R := by omega
    have h₆ : X=V := Nat.eq_of_mul_eq_mul_right hr (by rw [←h₅,ha,h₅,mul_comm])
    have h₇ : Y=V+1 := Nat.eq_of_mul_eq_mul_right hr (by rw [←h₅,hb,h₅];ring)
    exact .inr ⟨h₆,h₇,h₅,h₅⟩
  exact .inl h₄

theorem factor_identity (l r : ℕ) (hd : 0<d) :
    mult l d * mult r (l*d) = mult r d * mult l (r*d) := by
  apply Nat.eq_of_mul_eq_mul_right (pos d hd)
  rw [mul_right_comm,←mult_eq l d,mul_comm,←mult_eq,mul_right_comm (mult r d),
    ←mult_eq,mul_comm (a (r*d)),←mult_eq,mul_left_comm]

theorem row_compare (he : ¬Decrease n) (hl : 0<l) (hd : 1<d) (hr : 0<r)
    (hs : (l+1)*(r*d)<n) (ha : mult l (r*d)=V) (hb : mult (l+1) (r*d)=V+1) :
    mult r d≤ mult r (l*d) ∧
    mult (l+1) d*(mult r (l*d)-mult r ((l+1)*d))+mult r d =
      (mult (l+1) d-mult l d)*mult r (l*d) ∧
    (mult r ((l+1)*d)< mult r (l*d) ∨
      (mult l d=V ∧ mult (l+1) d=V+1 ∧
       mult r (l*d)=mult r d ∧ mult r ((l+1)*d)=mult r d)) := by
  have hd' : 0<d := by omega
  have h₀ : mult l d< mult (l+1) d := by
    have hh := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self l) hd')
    rw [mult_eq l d,mult_eq (l+1) d] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have h₁ := factor_identity l r hd'
  have h₂ := factor_identity (l+1) r hd'
  rw [ha] at h₁
  rw [hb] at h₂
  apply compare (hl.trans_le (mult_lower hd' _)) h₀ (hr.trans_le (mult_lower hd' _)) h₁ h₂
  rw [←hb,←ha]
  rcases (show ¬2∣l ∨ ¬2∣l+1 by omega) with h|h
  · apply Or.inl
    apply mono_product he hl hd hr (.inl h)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ l)).trans_lt hs
  exact .inr (mono_product he (by omega) hd hr (.inl h) (by rwa [mul_assoc]))

end A211384Direct20
#print axioms A211384Direct20.row_compare
