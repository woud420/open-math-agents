import A211384GrowthTripleOdd

/-!
# The prime two paired with an odd prime
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

variable {G C : ℕ}

theorem eleven (hr : 500≤r) (hg : 0<G)
    (he : ¬Decrease (2*(2*11*r))) (h : Bound (2*(2*11*r)) 2 11 r G C) :
    512*G^2 < C^2 := by
  have h₁ := single he h.symm (by decide) (by decide) (by omega)
    (x:=21) (by decide) (.inl (by decide)) (by omega)
  have h₂ := super he (x:=4) (y:=5) (d:=r) (by decide) (by decide)
    (by omega) (.inr (by decide)) (by omega)
  have h₃ := super he (x:=3) (y:=3) (d:=4*r) (by decide) (by decide)
    (by omega) (.inl (by decide)) (by omega)
  rw [show 3*(4*r)=12*r by omega] at h₃
  have h₄ := (Nat.mul_le_mul (increasing.monotone (show 11*r ≤ 12*r by omega))
    (increasing.monotone (show 11*r ≤ 12*r by omega))).trans
    (h₃.trans (Nat.mul_le_mul_right _ (increasing.monotone
      (show 3*3*(4*r) ≤ 2*(2*11*r) by omega))))
  have h₅ := h₂.trans (Nat.mul_le_mul_right _ (increasing.monotone (show 4*5*r ≤ 21*r by omega)))
  have h₆ : G^2*a (5*r) ≤ C^2*a (2*r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (show 0<4*r by omega))
      (Nat.mul_pos (pos _ (show 0<11*r by omega)) (pos r (by omega))))
    calc
      _ = G^2*(a (4*r)*a (5*r))*(a (11*r)*a r) := by ring
      _ ≤ G^2*(a (21*r)*a r)*(a (11*r)*a r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅)
      _ = G*(G*a (21*r))*(a r*a r)*a (11*r) := by ring
      _ ≤ G*(C*a (11*r))*(a r*a r)*a (11*r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))
      _ = G*C*(a (11*r)*a (11*r))*(a r*a r) := by ring
      _ ≤ G*C*(a (2*(2*11*r))*a (4*r))*(a r*a r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)
      _ = (C*a (4*r)*a r)*(G*(a (2*(2*11*r))*a r)) := by ring
      _ ≤ (C*a (4*r)*a r)*(C*(a (2*r)*a (11*r))) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h₇ := Nat.mul_le_mul_right (a (2*r)) (double_floor (small he)
    (show 500 ≤ 2*r by omega) (by omega))
  rw [←mult_eq] at h₇
  have h₈ := Nat.mul_lt_mul_of_pos_left (h₇.trans_lt (increasing
    (show 2*(2*r) < 5*r by omega))) (show 0 < G^2 by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*r))
  exact (show 512*G^2*a (2*r) = G^2*(512*a (2*r)) by ring).trans_lt (h₈.trans_le h₆)

theorem even (hq : q.Prime) (ho : 2<q) (h₅ : q≠5) (hr : 500≤r) (hg : 0<G)
    (he : ¬Decrease (2*(2*q*r))) (h : Bound (2*(2*q*r)) 2 q r G C) :
    512*G^2 < C^2 := by
  by_cases h₁₁ : q=11
  · subst q; exact eleven hr hg he h
  let l := 2*((q+2)/6)+1
  have hq' := (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)))
  have hl : 0 < l ∧ q≤3*l ∧ 9*l<4*q ∧ 2*l<q := by
    by_cases hq₀ : 15≤q
    · unfold l;omega
    unfold l
    interval_cases q <;> omega
  have h₁ := interval he h (by decide) (by omega) (l:=l) hl.1
    (x:=3) (y:=3) (by decide) (by decide) (.inr (by unfold l;omega)) (.inl (by decide))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    hl.2.1
  have h₂ := single he h.symm (by omega) (by decide) (by omega)
    (x:=2*q-1) (by omega) (.inl (by omega)) (by
      rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  refine overlap he h₁ h₂ (hr.trans (Nat.le_mul_of_pos_left _ (by omega)))
    (Nat.mul_le_mul_right _ (by omega)) ?_ ?_ hg
  · rw [←mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.even
