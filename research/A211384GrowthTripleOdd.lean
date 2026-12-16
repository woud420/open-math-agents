import A211384GrowthTripleIntervals

/-!
# Two odd primes force a growth constraint at a triple drop
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

variable {G C : ℕ}

theorem odd_windows (hp : 3≤p) (hq : 11≤q) (ho : p<q) (hπ : ¬2∣p)
    (hr : 500≤r) (hg : 0<G)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    512*G^2 < C^2 := by
  let x := 2*((3*p+1)/4)+1
  let y := 2*((2*p+1)/3)+1
  have hx : 3*p ≤ 2*x ∧ 5*x≤9*p := by
    by_cases hp' : 5 ≤ p
    · unfold x; omega
    have : p=3 := by omega
    subst p;decide
  have hy : 4*p < 3*y ∧ 3*y≤5*p := by
    by_cases hp' : 6 ≤ p
    · unfold y; omega
    rcases (show p=3 ∨ p=5 by omega) with rfl|rfl <;> decide
  have hr' : 1<r := by omega
  have h₁ : x*((q+1)/2)*2 < 2*p*q := by
    have h₀ := Nat.mul_le_mul hx.2 (show (q+1)/2*2≤q+1 by omega)
    nlinarith
  have h₂ : y*((q+2)/3)*3 < 2*p*q := by
    have h₀ := Nat.mul_le_mul hy.2 (show (q+2)/3*3≤q+2 by omega)
    nlinarith
  rw [←mul_assoc 2,←mul_assoc 2] at he h
  have h₃ := interval he h (by omega) hr' (l:=2) (by decide)
    (x:=x) (y:=(q+1)/2) (by omega) (by omega) (.inl hπ) (.inl (by unfold x; omega))
    (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (Nat.mul_lt_mul_of_pos_right h₁ (by omega)) (by omega)
  have h₄ := interval he h (by omega) hr' (l:=3) (by decide)
    (x:=y) (y:=(q+2)/3) (by omega) (by omega) (.inl hπ) (.inl (by unfold y;omega))
    (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (Nat.mul_lt_mul_of_pos_right h₂ (by omega)) (by omega)
  apply overlap he h₃ h₄ (hr.trans (Nat.le_mul_of_pos_left _ (by omega))) _ _ _ hg
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega)

theorem odd_close (hp : 3≤p) (hq : q<2*p) (ho : p<q) (hr : 500≤r) (hg : 0<G)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    512*G^2 < C^2 := by
  have h₁ := single he h (by omega) (by omega) (by omega)
    (x:=2*p-1) (by omega) (.inl (by omega)) (by
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) (by omega))
  have h₂ := single he h.symm (by omega) (by omega) (by omega)
    (x:=2*q-1) (by omega) (.inl (by omega)) (by
      rw [mul_comm p q,←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) (by omega))
  refine overlap he h₁ h₂ (hr.trans (Nat.le_mul_of_pos_left _ (by omega)))
    (Nat.mul_le_mul_right _ (by omega)) ?_ ?_ hg
  · rw [←mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.mul_le_mul_right q hp; omega) (by omega)

theorem odd (hp : p.Prime) (hq : q.Prime) (hp₀ : 3≤p) (ho : p<q)
    (hr : 500≤r) (hg : 0<G)
    (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    512*G^2 < C^2 := by
  have hπ : ¬2∣p := fun hh => hp₀.not_gt (show p<3 by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh;omega)
  by_cases hq₀ : 11≤q
  · exact odd_windows hp₀ hq₀ ho hπ hr hg he h
  by_cases hq₁ : q<2*p
  · exact odd_close hp₀ hq₁ ho hr hg he h
  have h₀ : p=3 ∧ q=7 := by
    have h₁ : q≠6 := by rintro rfl; revert hq; decide
    have h₂ : q≠8 := by rintro rfl; revert hq; decide
    have h₃ : q≠9 := by rintro rfl; revert hq; decide
    have h₄ : q≠10 := by rintro rfl; revert hq; decide
    omega
  obtain ⟨rfl,rfl⟩ := h₀
  have h₁ := single he h.symm (by decide) (by decide) (by omega)
    (x:=13) (by decide) (.inl (by decide)) (by omega)
  have h₂ := interval he h (by decide) (by omega) (l:=4) (by decide)
    (x:=5) (y:=2) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
    (by omega) (by omega) (by decide)
  exact overlap he h₁ h₂ (by omega) (by omega) (by omega) (by omega) hg

end A211384GrowthTriple
#print axioms A211384GrowthTriple.odd
