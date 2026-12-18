import A211384Direct22Divisor
import A211384GreedyDivide

/-!
# The two congruences for the last quotient of a bad double

Let R=M(2d)/a(d) and J=M(2d-1). The residue of the quotient
K=Q₂(d) modulo RJ is fixed before the last two terms are known.
One may replace J by any positive divisor of it.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {K L R J t z : ℕ}

/-- The distance t back from a previous quotient L to the
residue forced by both greedy moduli. -/
def Fits (d J L t : ℕ) : Prop :=
  t< stride 2 d*J ∧ L ≡ t [MOD stride 2 d] ∧
  L*a d ≡ t*a d+1 [MOD J]

theorem combine (hc : R.Coprime J) (h₁ : x ≡ y [MOD R]) (h₂ : x ≡ y [MOD J]) :
    x ≡ y [MOD R*J] := by
  rcases le_total x y with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr
      (hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp h₁) ((Nat.modEq_iff_dvd' h).mp h₂))
  exact ((Nat.modEq_iff_dvd' h).mpr
      (hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp h₁.symm)
        ((Nat.modEq_iff_dvd' h).mp h₂.symm))).symm

theorem grid (hd : 3≤d) (hu : Bad (2*d)) (hj : J∣M (2*d-1))
    (hf : Fits d J L t) :
    L ≡ mult 2 d+t [MOD stride 2 d*J] := by
  have h₀ := (unit_coprime (by omega) hu).of_dvd_right hj
  rw [stride_eq (by decide : 2≤2) (by omega : 2≤d)] at h₀
  have h₁ := h₀.of_dvd_left (dvd_mul_left ..)
  have h₂ := h₀.of_dvd_left (dvd_mul_right ..)
  have h₃ := (stride_dvd (by decide : 2≤2) (by omega : 2≤d)).modEq_zero_nat.add_right t
  rw [zero_add] at h₃
  refine combine h₁ (hf.2.1.trans h₃.symm) ?_
  have h₄ := ((meeting (by omega) hu).2.of_dvd hj).add_left (t*a d)
  rw [mult_eq 2 d,add_comm (t*a d) (mult 2 d*a d),←add_mul] at h₄
  have h₅ := hf.2.2.trans h₄.symm
  rw [mul_comm L,mul_comm (mult 2 d+t)] at h₅
  exact Nat.ModEq.cancel_left_of_coprime h₂.symm.gcd_eq_one h₅

theorem neighbors (hd : 3≤d) (hu : Bad (2*d)) (hj : J∣M (2*d-1))
    (hf : Fits d J L t) :
    mult 2 d+t≤L ∨ L+(stride 2 d*J-t)≤ mult 2 d := by
  have h₀ := grid hd hu hj hf
  rcases le_or_gt (mult 2 d+t) L with h|h
  · exact .inl h
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₀)
  have h₂ := hf.1
  exact .inr (by omega)

end A211384Direct23
#print axioms A211384Direct23.neighbors
