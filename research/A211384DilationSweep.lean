import A211384DilationDescent

/-!
# Propagation of both gcd conditions through all earlier rows
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y z i E n t b H : ℕ}

/-- Lower bound for P times Q_i(x). In row i compare both
columns, allowing the comparison to fail only at E times a(i). -/
def sweep (x E : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => incrementAt x*E
  | i+2 =>
    let P := incrementAt x*E
    let V := afterMult (sweep x E (i+1)) (columnStep (i+2) (x-1) P)
    afterMult (min V (a (i+2)*E-1)) (columnStep (i+2) x P)

theorem sweep_le (he : 0<E) (hi : 0 < i) (hx : i≤x) :
    sweep x E i ≤ mult i x*(incrementAt x*E) := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have hP := Nat.mul_pos h₀ he
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      rw [sweep]
      exact Nat.le_mul_of_pos_left _ (mult_lower (by omega) 1)
    | succ k =>
      rw [sweep]
      apply afterMult_le _ (columnStep_dvd hi _ _)
      by_cases hs : mult (k+2) x * incrementAt x < a (k+2)
      · have h₁ := predecessor_order (by omega : 2≤k+2) hx
        have h₂ := gap_step (show x-1<x by omega) hi hs
        have h₃ := Nat.mul_lt_mul_of_pos_right h₁ hP
        have h₄ := Nat.mul_lt_mul_of_pos_right h₂ hP
        rw [show k+2-1=k+1 by omega] at h₃
        have h₅ := (ih (by omega) (by omega)).trans_lt h₃
        exact (min_le_left ..).trans_lt ((afterMult_le h₅
          (columnStep_dvd hi _ _)).trans_lt h₄)
      have h₁ := Nat.mul_le_mul_right E (le_of_not_gt hs)
      rw [mul_assoc] at h₁
      have h₂ := Nat.mul_pos (pos _ hi) he
      exact (min_le_right ..).trans_lt ((Nat.sub_lt h₂ (by decide : 0<1)).trans_le h₁)

theorem sweep_descent (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hcheck : a (y-1) ≤ sweep x (incrementAt y) (y-1)) :
    Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ := incrementAt_pos (show 0<y by omega)
  have h₂ : incrementAt y≤1 := by
    by_contra! hh
    have hp := hh.trans_le (Nat.le_mul_of_pos_left _ h₀)
    have h₃ := fast_prior (show 0<x-1 by omega) (by omega) (show y-1<y by omega)
      (by omega : 2≤y) ho hxy hp hs
    exact h₃.not_ge (hcheck.trans (sweep_le h₁ (by omega) (by omega)))
  have h₃ := increasing (show y-1<y by omega)
  have h₄ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₂;omega⟩
  have h₅ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₅
  exact ⟨h₄,y,h₅.trans_le hxy,h₄⟩

end A211384Global
#print axioms A211384Global.sweep_le
#print axioms A211384Global.sweep_descent
