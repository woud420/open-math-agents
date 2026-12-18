import A211384Direct23Reduce

/-!
# Descent at the previous joint residue

Relative to the previous joint residue L−t the next possible
drop costs an extra full period. In particular, no product bound
is needed if the period is at least L.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {L J : ℕ}

theorem shifted (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hg : mult 2 (d-1)*(a d-a (d-1))<(stride 2 d*J+t)*a d+floorGap d)
    (ht : t*a d+(M (2*d-1)+1)<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 (d-1)≤ mult 2 d+t ∧
      mult 2 (d-1)≤ t*a d+rise d := by
  have h₀ := growth_residue (by omega) hu hj hf
  obtain ⟨h₂,_,h₃,_⟩ := data (by omega) hu
  have h₄ := floor_le (by omega) hu
  rw [add_mul] at hg
  have h₅ : mult 2 (d-1)*(a d-a (d-1))≤t*a d+rise d := by
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp h₀.symm)
    omega
  have h₆ : a d-a (d-1)=1 := by
    by_contra! hh
    have h₇ := increasing (show d-1<d by omega)
    have h₈ := Nat.mul_le_mul_left (mult 2 (d-1)) (by omega : 2≤a d-a (d-1))
    rw [mul_comm _ 2] at h₈
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,by omega⟩
  have h₇ := h₅
  rw [h₆,mul_one] at h₇
  rw [Nat.mul_sub] at h₅
  rw [prior_eq hu,mult_eq 2 (d-1)] at h₂
  refine ⟨hb,⟨d,by omega,hb⟩,?_,h₇⟩
  apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<d))
  rw [add_mul]
  omega

theorem shifted_wide (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hw : mult 2 (d-1)≤ stride 2 d*J+t)
    (ht : t*a d+(M (2*d-1)+1)<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) := by
  have h₀ := pos _ (show 0<d-1 by omega)
  have h₁ := pos _ (show 0<d by omega)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : 0< mult 2 (d-1) := by omega
  have h₄ := Nat.mul_lt_mul_of_pos_left (by omega : a d-a (d-1)<a d) h₃
  have h₅ := h₄.trans_le (Nat.mul_le_mul_right _ hw)
  obtain ⟨hb,he,_⟩ := shifted hd hn hu hj hf (by omega) ht
  exact ⟨hb,he⟩

end A211384Direct23
#print axioms A211384Direct23.shifted
#print axioms A211384Direct23.shifted_wide
