import A211384TriFiveHalf

/-!
# Removing seven and forcing a constant triple quotient at fifteen
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m s q : ℕ}

theorem five_split (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m))) :
    (mult 2 m=11 ∧ 11∣31*a s+1 ∧ 7*a m < 10*a s) ∨
    (mult 2 m=15 ∧ 15∣31*a s+1 ∧ 30*a m=31*a s+1 ∧
      ∀ i, s ≤ i → i ≤ m → mult 3 i=16) := by
  obtain ⟨_,ha,_,_,hc,_⟩ := five_grid hm hu hv he hq hs h
  obtain ⟨ht,ht',_,_⟩ := five_half hm hu hv he hq hs h hmin
  have h₀ : 7∣a s := (by decide : 7∣a 5).trans (term_dvd (by rw [hs];exact dvd_mul_right ..))
  have h₁ := increasing.id_le s
  have h₂ : 5000000 < 2*(2*m) := lt_of_not_ge fun hh => bounded _ hh hu
  have hl : 4 ≤ a s := by omega
  rw [mult_eq 2 m] at he
  have hs' : 2*(mult 2 m*a m)=31*a s+1 := by omega
  clear * - ht ht' hs' h₀ hl hc
  rcases ht with ht|ht|ht <;> rw [ht] at hs'
  · have hd : 7∣31*a s+1 := by rw [← hs']; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    omega
  · exact .inl ⟨ht,by rw [←hs'];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _, by linarith⟩
  refine .inr ⟨ht,by rw [←hs'];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _,by linarith,?_⟩
  clear h₀
  intro i hi hi'
  have h₃ := increasing.monotone hi
  have h₄ := increasing.monotone hi'
  have h₅ := increasing.monotone (Nat.mul_le_mul_left 3 hi)
  have h₆ := increasing.monotone (Nat.mul_le_mul_left 3 hi')
  rw [mult_eq 3 s,hc] at h₅
  rw [mult_eq 3 m,ht',ht] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right (show 15*a i < mult 3 i*a i by rw [←mult_eq];omega)
  have h₈ := Nat.lt_of_mul_lt_mul_right (show mult 3 i*a i < 17*a i by rw [←mult_eq];omega)
  omega

end A211384Edge
#print axioms A211384Edge.five_split
