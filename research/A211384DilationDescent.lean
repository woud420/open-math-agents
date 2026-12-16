import A211384DilationOrdered

/-!
# A two-column descent test before the original product
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y n t z b H : ℕ}

theorem adjacent_row_descent (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hcheck : ∀ i, 3 ≤ i → i<min x y →
      ¬RowObstruction i (max x y) (incrementAt x*incrementAt y)) :
    Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ : incrementAt y≤1 := by
    by_contra! hh
    have h₂ : LightPair x y :=
      ⟨hx,by omega,hh.trans_le (Nat.le_mul_of_pos_left _ h₀),
        (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    rcases le_total y x with h|h
    · rw [min_eq_right h,max_eq_left h] at hcheck
      obtain ⟨i,hi,hiy,hr⟩ := h₂.obstruction h
      exact hcheck i hi hiy hr
    rw [min_eq_left h,max_eq_right h,mul_comm (incrementAt x)] at hcheck
    obtain ⟨i,hi,hix,hr⟩ := h₂.symm.obstruction h
    exact hcheck i hi hix hr
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₃,y,h₄.trans_le hxy,h₃⟩

theorem row_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ∀ i, 3 ≤ i → i<min x y →
      ¬RowObstruction i (max x y) (incrementAt x*incrementAt y)) :
    Bad y ∧ Earlier n := by
  apply adjacent_row_descent hx hy hc hxy _ hcheck
  have h₃ := increasing.monotone (show t≤x-1 by omega)
  have h₄ := increasing.monotone (show z≤y-1 by omega)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (show incrementAt x≤a x-a t by unfold incrementAt;omega)
    (show incrementAt y≤a y-a z by unfold incrementAt;omega))).trans ?_
  by_contra! h₅
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ := corner_residue hu ht hz ha hb h₁ h₂
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₆) ((Nat.modEq_iff_dvd' h₆.le).mp h₇.symm)
  omega

theorem double_gcd_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ∀ d e, 2≤d → 2≤e → 2*d<min x y → 2*e<min x y → d.lcm e<min x y →
      (a d).gcd (a (max x y))∣incrementAt x*incrementAt y ∨
      (a e).gcd (a (max x y-1))∣incrementAt x*incrementAt y) :
    Bad y ∧ Earlier n := by
  apply row_descent hu hx hy hc ht hz hxy ha hb h₁ h₂ hs
  intro i hi hi' hr
  obtain ⟨_,_,_,_,_,_,_,d,e,hd,he,hdi,hei,hd₂,he₂,hh,hh',_⟩ := hr
  have h₀ := Nat.le_of_dvd (show 0 < i by omega) (Nat.lcm_dvd hdi hei)
  exact (hcheck d e hd he (by omega) (by omega) (by omega)).elim hh hh'

end A211384Global
#print axioms A211384Global.adjacent_row_descent
#print axioms A211384Global.row_descent
#print axioms A211384Global.double_gcd_descent
