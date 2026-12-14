import A211384GreedyDoubleGeneral

/-!
# Two nested multiples in a bad block give a lower bound for its width
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem nested_block {n d l r : ℕ} (hd : 2≤d) (hl : d<n)
    (ha : l∣n-d) (hb : r∣n-1) (hr : 0<r) (hi : r<l) (hu : Bad n) :
    let A := a l
    let P := a r
    let T := a (n-1)-a (n-d)
    let Q := a (n-d)/A
    ∃ e, 0<e ∧ a (n-1)/P=Q+e ∧
      P*e=(A-P)*Q+T ∧ P≤(A-P)*Q+cost (n-d) (d-1) ∧
      P∣(A-P)*Q+T := by
  intro A P T Q
  have h₀ := increasing (show n-d<n-1 by omega)
  have h₁ : P<A := increasing hi
  have h₂ : A*Q=a (n-d) := Nat.mul_div_cancel' (term_dvd ha)
  have h₃ : P*(a (n-1)/P)=a (n-1) := Nat.mul_div_cancel' (term_dvd hb)
  have h₄ : Q<a (n-1)/P := by
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right Q h₁.le).trans_lt
      (show A*Q<P*(a (n-1)/P) by omega))
  let e := a (n-1)/P-Q
  have he : 0<e := Nat.sub_pos_of_lt h₄
  have h₅ : a (n-1)/P=Q+e := (Nat.add_sub_of_le h₄.le).symm
  have h₆ : P*e=(A-P)*Q+T := by
    rw [h₅,mul_add] at h₃
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right Q h₁.le
    unfold T;omega
  have h₇ : 2≤n-d := (show 2≤l by omega).trans (Nat.le_of_dvd (by omega) ha)
  have h₈ := greedy_ceiling h₇ (by omega) hu
  rw [show n-1-(n-d)=d-1 by omega,hu.2.2.2.2] at h₈
  have h₉ := Nat.le_mul_of_pos_right P he
  exact ⟨e,he,h₅,h₆,by unfold T at *;omega,⟨e,h₆.symm⟩⟩

#print axioms nested_block
end A211384Greedy
