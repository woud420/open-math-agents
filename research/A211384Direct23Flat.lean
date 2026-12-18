import A211384Direct23Shift

/-!
# The residue at zero

Suppose the previous quotient L satisfies both congruences at d.
Then L M(d) ≤ M(2d) M(2d−1) suffices for exact equality of the
quotients. The smaller step is one whenever M(2d−1)+1 < 2L.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22

theorem equal (hd : 3≤d) (hu : Bad (2*d))
    (hr : stride 2 d∣mult 2 (d-1))
    (hj : M (2*d-1)∣mult 2 (d-1)*a d-1)
    (hg : mult 2 (d-1)*(a d-a (d-1))≤M (2*d)*M (2*d-1)) :
    mult 2 d=mult 2 (d-1) ∧ rise d=mult 2 (d-1)*(a d-a (d-1)) := by
  have h₀ := pos _ (show 0<d by omega)
  have h₁ := mult_lower (show 0<d-1 by omega) 2
  have h₂ := increasing (show d-1<d by omega)
  have h₃ := Nat.mul_pos (show 0< mult 2 (d-1) by omega) h₀
  have h₄ : 0< stride 2 d := Nat.pos_of_dvd_of_pos
    (stride_dvd (by decide) (by omega))
    ((by decide : 0<2).trans_le (mult_lower (by omega) _))
  have h₅ := modulus_pos (show 3≤2*d-1 by omega)
  have hf : Fits d (M (2*d-1)) (mult 2 (d-1)) 0 := by
    refine ⟨Nat.mul_pos h₄ h₅,hr.modEq_zero_nat,?_⟩
    rw [zero_mul,zero_add]
    exact ((Nat.modEq_iff_dvd' h₃).mpr hj).symm
  have h₆ := growth_residue hd hu (dvd_refl _) hf
  rw [zero_mul,zero_add,mul_right_comm (stride 2 d),
    mul_comm (stride 2 d),←stride_eq (by decide : 2≤2) (by omega : 2≤d)] at h₆
  obtain ⟨h₇,h₈,h₉,_⟩ := data hd hu
  have h₁₀ : M (2*d-1)+1≤M (2*d)*M (2*d-1) := by
    have h₁₁ : 2≤M (2*d) := by
      rw [stride_eq (by decide : 2≤2) (by omega : 2≤d)]
      exact ((show 2≤d by omega).trans (increasing.id_le d)).trans
        (Nat.le_mul_of_pos_right _ h₄)
    have h₁₂ := Nat.mul_le_mul_right (M (2*d-1)) h₁₁
    omega
  have h₁₁ := Nat.mul_pos (show 0< mult 2 (d-1) by omega) (Nat.sub_pos_of_lt h₂)
  have hh : rise d=mult 2 (d-1)*(a d-a (d-1)) := by
    rcases lt_trichotomy (rise d) (mult 2 (d-1)*(a d-a (d-1))) with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₆.symm)
      omega
    · exact h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₆)
    omega
  refine ⟨Nat.eq_of_mul_eq_mul_right h₀ ?_,hh⟩
  rw [prior_eq hu,mult_eq 2 (d-1),hh,←mul_add,Nat.add_sub_of_le h₂.le] at h₇
  exact h₇.symm

theorem flat (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hr : stride 2 d∣mult 2 (d-1))
    (hj : M (2*d-1)∣mult 2 (d-1)*a d-1)
    (hg : mult 2 (d-1)*M d≤M (2*d)*M (2*d-1))
    (ht : M (2*d-1)+1<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧ rise d=mult 2 d ∧ 3∣mult 2 d := by
  obtain ⟨h₀,h₁⟩ := equal (by omega) hu hr hj
    ((Nat.mul_le_mul_left _ (greedy d (by omega))).trans hg)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ := (data (by omega) hu).2.2
  have h₄ : a d-a (d-1)=1 := by
    by_contra! hh
    have h₅ := Nat.mul_le_mul_left (mult 2 (d-1)) (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₅
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,by omega⟩
  rw [h₄,mul_one,←h₀] at h₁
  exact ⟨hb,⟨d,by omega,hb⟩,h₀,h₁,h₁ ▸ h₃.2⟩

end A211384Direct23
#print axioms A211384Direct23.equal
#print axioms A211384Direct23.flat
