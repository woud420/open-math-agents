import A211384Direct24Scale
import A211384GreedyMissing

/-!
# A single gcd test for a unit increase at the half-index

For the trial value L(Y+1), where Y=a(d−1), a strong overlap
with both final moduli forces T=L. Then X divides L(Y+1), so
X/gcd(X,L) divides G−1. A large odd modulus is allowed.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {b c j h : ℕ}

theorem unit_divisor (hd : 3≤d) (hu : Bad (2*d)) (ht : rise d=mult 2 (d-1)) :
    missing (a d) (mult 2 (d-1))∣a d-a (d-1)-1 := by
  have h₀ := (data hd hu).1
  rw [prior_eq hu,mult_eq 2 (d-1),ht] at h₀
  apply (lift_iff (pos _ (by omega : 0<d))).mp
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,Nat.sub_sub]
  exact Nat.dvd_sub (dvd_mul_left ..) (h₀.symm ▸ dvd_mul_left ..)

theorem exact_half (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (ht : rise d=mult 2 (d-1))
    (hg : M d≤missing (a d) (mult 2 (d-1))) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 := by
  have h₀ := unit_divisor (by omega) hu ht
  have h₁ := greedy d (by omega)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : a d=a (d-1)+1 := by
    by_contra! hh
    have := Nat.le_of_dvd (by omega : 0<a d-a (d-1)-1) h₀
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,h₃⟩
  obtain ⟨h₄,_,_,h₅⟩ := data (by omega) hu
  rw [prior_eq hu,mult_eq 2 (d-1),ht,←mul_add_one,←h₃] at h₄
  have h₆ := Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d)) h₄
  obtain ⟨t,h₇,_⟩ := fits_exists (by omega) hu (dvd_refl (M (2*d-1))) (mult 2 (d-1))
  have h₈ := grid (by omega) hu (dvd_refl (M (2*d-1))) h₇
  rw [←h₆] at h₈
  have h₉ := Nat.ModEq.add_left_cancel' _ (show mult 2 (d-1)+0 ≡ mult 2 (d-1)+t
      [MOD stride 2 d*M (2*d-1)] by rwa [add_zero])
  have h₁₀ := h₉.eq_of_lt_of_lt (by have := h₇.1;omega) h₇.1
  subst t
  exact ⟨hb,⟨d,by omega,hb⟩,h₆.symm,ht ▸ h₅,h₇⟩

theorem paired (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : M (2*d-1)+1< mult 2 (d-1)+anchor d (mult 2 (d-1)))
    (hb : mult 2 (d-1)<max 3 (floorGap d)+anchor d (mult 2 (d-1)))
    (hg : M d≤missing (a d) (mult 2 (d-1))) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 :=
  exact_half hd hn hu (le_antisymm (upper (by omega) hu hj) (lower (by omega) hu hb)) hg

end A211384Direct24
#print axioms A211384Direct24.paired
