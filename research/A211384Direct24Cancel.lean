import A211384Direct24Overshoot

/-!
# Removal of the forced common part of the two quotients

When the total rise is L, the constrained part of both quotients
can be cancelled first. Only the overlap of X with L/gcd(L,R)
matters, where R=M(2d)/X. This can remove all common factors
with X even when gcd(X,L) is large.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {L D : ℕ}

theorem remove (hd : 3≤d) (hu : Bad (2*d)) (ht : rise d=mult 2 (d-1))
    (hL : D∣mult 2 (d-1)) (hK : D∣mult 2 d) :
    missing (a d) (mult 2 (d-1)/D)∣a d-a (d-1)-1 := by
  have h₀ := mult_lower (show 0<d-1 by omega) 2
  have h₁ := Nat.pos_of_dvd_of_pos hL (show 0< mult 2 (d-1) by omega)
  have h₂ := (data hd hu).1
  rw [prior_eq hu,mult_eq 2 (d-1),ht,←mul_add_one] at h₂
  have h₃ : mult 2 (d-1)/D*(a (d-1)+1)=mult 2 d/D*a d := by
    apply Nat.eq_of_mul_eq_mul_left h₁
    rwa [←mul_assoc,Nat.mul_div_cancel' hL,←mul_assoc,Nat.mul_div_cancel' hK]
  apply (lift_iff (pos _ (by omega : 0<d))).mp
  rw [Nat.sub_sub,Nat.mul_sub,h₃]
  exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..)

theorem remove_bad (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (ht : rise d=mult 2 (d-1))
    (hL : D∣mult 2 (d-1)) (hK : D∣mult 2 d)
    (hg : Nat.gcd (a d) (mult 2 (d-1)/D)≤a d/M d) :
    Bad d ∧ Earlier (2*d) := by
  have h₀ := remove (by omega) hu ht hL hK
  have h₁ := greedy d (by omega)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ := Nat.mul_le_mul_right (M d) hg
  rw [Nat.div_mul_cancel (modulus_dvd (by omega))] at h₃
  have h₄ : M d≤missing (a d) (mult 2 (d-1)/D) := by
    have h₅ := Nat.gcd_pos_of_pos_left (mult 2 (d-1)/D) (pos _ (show 0<d by omega))
    exact (Nat.le_div_iff_mul_le h₅).mpr (by rwa [mul_comm])
  have h₅ : a d=a (d-1)+1 := by
    by_contra! hh
    have := Nat.le_of_dvd (by omega : 0<a d-a (d-1)-1) h₀
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,h₅⟩
  exact ⟨hb,d,by omega,hb⟩

theorem stripped (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (ht : rise d=mult 2 (d-1))
    (hg : Nat.gcd (a d) (missing (mult 2 (d-1)) (stride 2 d))≤a d/M d) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 := by
  have h₀ := remove_bad hd hn hu ht (Nat.gcd_dvd_left ..)
    ((Nat.gcd_dvd_right ..).trans (stride_dvd (by decide) (by omega))) hg
  obtain ⟨h₁,_,_,h₂⟩ := data (by omega) hu
  rw [prior_eq hu,mult_eq 2 (d-1),ht,←mul_add_one,←h₀.1.2.2.2.2] at h₁
  have h₃ := Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d)) h₁
  have h₄ : stride 2 d∣mult 2 (d-1) := h₃.symm ▸ stride_dvd (by decide) (by omega)
  have h₅ := (meeting (by omega) hu).2
  rw [mult_eq 2 d,←h₃] at h₅
  have h₆ : 0< stride 2 d := Nat.pos_of_dvd_of_pos h₄
    ((by decide : 0<2).trans_le (mult_lower (by omega) _))
  refine ⟨h₀.1,h₀.2,h₃.symm,ht ▸ h₂,Nat.mul_pos h₆ (modulus_pos (by omega)),
    h₄.modEq_zero_nat,?_⟩
  rwa [zero_mul,zero_add]

end A211384Direct24
#print axioms A211384Direct24.stripped
