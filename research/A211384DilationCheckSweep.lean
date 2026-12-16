import A211384DilationSweepCorner

/-!
# A single gcd of the two predecessor terms suffices
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

private theorem after_floor (u d : ℕ) : d≤afterMult u d := by
  unfold afterMult
  rw [add_mul,one_mul]
  omega

private theorem after_strict (u d : ℕ) (hd : 0<d) : u<afterMult u d := by
  unfold afterMult
  rw [add_mul,one_mul]
  exact Nat.lt_div_mul_add hd

private theorem from_last {x j E : ℕ} (he : 1<E)
    (h₀ : 0<a (j+2)) (h₁ : a (j+2)≤columnStep (j+2) (x-1) (incrementAt x*E))
    (h₂ : 0<columnStep (j+2) x (incrementAt x*E)) :
    a (j+2) ≤ sweep x E (j+2) := by
  rw [sweep]
  apply le_trans _ (after_strict _ _ h₂).le
  apply le_min (h₁.trans (after_floor _ _))
  have := Nat.mul_lt_mul_of_pos_left he h₀
  rw [mul_one] at this
  omega

theorem last_descent {x y n : ℕ} (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hcheck : (a (y-1)).gcd (a (x-1)) ≤ incrementAt x*incrementAt y) :
    Bad y ∧ Earlier n := by
  rcases lt_or_ge 1 (incrementAt y) with he|he
  · apply sweep_descent hy hc ho hxy hs
    have h₀ := pos _ (show 0<y-1 by omega)
    have h₁ := Nat.mul_pos (incrementAt_pos (show 0<x by omega))
      (incrementAt_pos (show 0<y by omega))
    have h₂ := Nat.mul_le_mul_left (missing (a (y-1)) (a (x-1))) hcheck
    rw [missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at h₂
    rw [show y-1=y-3+2 by omega] at h₀ h₂ ⊢
    exact from_last he h₀ h₂ (Nat.mul_pos (missing_pos _ h₀) h₁)
  have h₃ := increasing (show y-1<y by omega)
  have h₄ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at he;omega⟩
  have h₅ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₅
  exact ⟨h₄,y,h₅.trans_le hxy,h₄⟩

end A211384Global
#print axioms A211384Global.last_descent
