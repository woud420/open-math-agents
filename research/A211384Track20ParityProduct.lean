import A211384Track20CubePass
import A211384Odd23Rise
import A211384Odd21Large

/-!
# A short product forces a decrease below the product itself
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {g L : ℕ}

theorem odd_even (hx : 0<x) (ho : ¬2∣x) (hy : 0<y) (ht : 2∣y)
    (he : ¬Decrease N) (hl : x*y<N) :
    a (2*x)*a y≤3*a (x*y) := by
  obtain ⟨z,hz⟩ := ht
  have h₀ : x*z*2=x*y := by rw [hz];ring
  have h₁ := super he hx (by omega : 0<z) (by decide : 1<2) (.inl ho) (h₀.trans_lt hl)
  rw [h₀,mul_comm x 2,mul_comm z 2,←hz,show a 2=3 by decide,mul_comm _ 3] at h₁
  exact h₁

theorem first_gain (hx : 26≤x) (ho : ¬2∣x) (hy : 1<y)
    (he : ¬Decrease N) (hl : x*y<N) :
    2*a x*a y<a (x*y) := by
  have h₀ := Nat.mul_le_mul_left x hy
  rw [mul_comm x 2] at h₀
  have h₁ := A211384Odd23.eight (fun _ => A211384GrowthTriple.small he) hx (h₀.trans_lt hl)
  have h₂ := Nat.mul_le_mul_right (a x) h₁
  rw [←mult_eq] at h₂
  have h₃ := Nat.mul_le_mul_right (a y) h₂
  have h₄ : a (2*x)*a y < 4*a (x*y) := by
    by_cases h : 2∣y
    · have := odd_even (by omega) ho (by omega) h he hl
      have := pos _ (Nat.mul_pos (by omega : 0<x) (by omega : 0<y))
      omega
    exact A211384Odd21.odd_gain he (by omega) ho hy h hl
  rw [mul_assoc] at h₃ ⊢
  omega

theorem mixed_gain (hx : 27≤x) (hy : 2≤y)
    (he : ¬Decrease N) (hl : x*y≤N) (heven : 2∣x ∨ ¬2∣y)
    (hy' : ¬2∣x → 26≤y) :
    2*a (x-1)*a y<a (x*y) := by
  have h₀ := Nat.mul_lt_mul_of_pos_right (show x-1<x by omega) (by omega : 0<y)
  have h₁ := h₀.trans_le hl
  by_cases h : 2∣x
  · exact (first_gain (by omega) (by omega : ¬2∣x-1) hy he h₁).trans (increasing h₀)
  have h₂ := first_gain (hy' h) (heven.resolve_left h) (by omega : 1<x-1)
    he (by rwa [mul_comm])
  rw [mul_right_comm,mul_comm y] at h₂
  exact h₂.trans (increasing h₀)

end A211384Track20
#print axioms A211384Track20.odd_even
#print axioms A211384Track20.first_gain
#print axioms A211384Track20.mixed_gain
