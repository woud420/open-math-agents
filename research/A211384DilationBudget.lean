import A211384DilationReduced

/-!
# A square bound accounting for every factor missed by both columns
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x y z P : ℕ}

def remainder (i x P : ℕ) :=
  missing (missing (a i) P) ((a x/common x)*(a (x-1)/common x))

theorem FirstRow.account (h : FirstRow i x P) :
    overlap i x x P * overlap i x (x-1) P * remainder i x P * (a i).gcd P = a i := by
  have hi := h.base
  have hx := h.small
  have hg : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have hc := Nat.coprime_div_gcd_div_gcd hg
  unfold overlap remainder common missing
  rw [←hc.gcd_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

theorem FirstRow.remainder_dvd (h : FirstRow i x P) (hz : z=x ∨ z=x-1) :
    remainder i x P ∣ mult i z := by
  have hi := h.base
  have ha := missing_pos P (pos _ (show 0 < i by omega))
  apply (lift_iff ha).mp
  apply ((lift_iff ha).mpr (h.factor hz)).trans
  apply Nat.mul_dvd_mul_right
  rcases hz with rfl|rfl
  · exact dvd_mul_right ..
  exact dvd_mul_left ..

theorem FirstRow.distance (h : FirstRow i x P) :
    mult i (x-1)+remainder i x P≤mult i x := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h.increases)
    (Nat.dvd_sub (h.remainder_dvd (.inl rfl)) (h.remainder_dvd (.inr rfl)))
  have := h.increases
  omega

theorem FirstRow.budget (h : FirstRow i x P) :
    let A := a i
    let D := remainder i x P
    let J := incrementAt i
    let R := overlap i x x P
    let S := overlap i x (x-1) P
    P+D*P<J ∧ A≤(J-P-D*P)*R ∧ A≤(J-P)*S ∧
      A*A.gcd P*D≤(J-P-D*P)*(J-P) := by
  intro A D J R S
  have hi := h.base
  have hp := h.level
  have hx := h.small
  have h₀ := h.prior (i-1) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right P (predecessor_order (by omega : 2 ≤ i) hx.le)
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_right P h.distance
  rw [add_mul] at h₂
  have h₃ := h.low
  have h₄ : P+D*P<J ∧ a i-mult i x*P ≤ J-P-D*P ∧ a i-mult i (x-1)*P ≤ J-P := by
    unfold J incrementAt D
    omega
  have h₅ := (h.overlap_floor (.inl rfl)).2.1.trans (Nat.mul_le_mul_right R h₄.2.1)
  have h₆ := (h.overlap_floor (.inr rfl)).2.1.trans (Nat.mul_le_mul_right S h₄.2.2)
  refine ⟨h₄.1,h₅,h₆,?_⟩
  have h₇ := Nat.mul_le_mul h₅ h₆
  rw [mul_mul_mul_comm _ R] at h₇
  apply Nat.le_of_mul_le_mul_right _ (pos _ (show 0 < i by omega))
  calc
    _ = a i*a i*D*(a i).gcd P := by unfold A;ring
    _ ≤ (J-P-D*P)*(J-P)*(R*S)*D*(a i).gcd P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₇)
    _ = _ := by
      have ha : R*S*D*(a i).gcd P=a i := h.account
      rw [mul_assoc _ (R*S) D,mul_assoc _ (R*S*D) _,ha]

end A211384Global
#print axioms A211384Global.FirstRow.account
#print axioms A211384Global.FirstRow.budget
