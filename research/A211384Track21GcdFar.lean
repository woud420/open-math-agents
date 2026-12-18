import A211384Track21GcdBand
import A211384Track21CoreFar
import A211384Track21Exclude

/-!
# The exceptional constant row forces a large reduced width

Every odd multiple inside the band realizes the same doubling quotient.
Small odd divisors of these multiples amplify the finite lower bound.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_flat_lower (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d)) :
    105105≤d ∧
    (∀ y s : ℕ, r*l<y → y<r*(l+1) → ¬2∣y → s∣y → 3≤ s →
      5000000< s*d ∧ mult 2 (s*d)=mult 2 d) := by
  have he₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hl := h.limits.2.1
  have ht₀ := h.grid_gap.1
  have h₁ (y : ℕ) (hy : r*l<y) (hy' : y<r*(l+1)) :
      p-1<y*d ∧ 2*y*d<l*(l+1)*(q-p) := by
    have hi := Nat.mul_lt_mul_of_pos_right hy (by omega : 0<d)
    have hj := Nat.mul_lt_mul_of_pos_right hy' (by omega : 0<d)
    rw [h.cofactor.1,ht,←mul_assoc l r,mul_comm l r]
    rw [mul_comm r (l+1),mul_assoc] at hj
    exact ⟨hi,by rw [mul_assoc,mul_assoc l];exact (Nat.mul_lt_mul_of_pos_left hj (by decide : 0<2)).trans_le (Nat.mul_le_mul_right _ hl)⟩
  have hd₀ : 105105≤d := by
    have hy : ¬2∣r*l+1 := by have := dvd_mul_of_dvd_right he₀ r;omega
    have hy' : r*l+1<r*(l+1) := by rw [Nat.mul_succ];omega
    obtain ⟨hi,hj⟩ := h₁ (r*l+1) (by omega) hy'
    have h₂ := (aligned_plateau h f he hb hd hr ht h₀ (by omega) hy' hy he₀).1
    have hp := (aligned_bounds h).2.2
    rw [mul_assoc] at hj
    have h₃ := high_binary he (show 120000≤(r*l+1)*d by omega) hj
    rw [h₂] at h₃
    exact le_of_not_gt fun hh => (binary_strict_cap hd (by omega)).not_ge h₃
  refine ⟨hd₀,?_⟩
  intro y s hy hy' ho hs hs₀
  have h₂ := (aligned_plateau h f he hb hd hr ht h₀ hy hy' ho he₀).1
  have h₃ := odd_subrow he hd (by omega) ho (h₁ y hy hy').2 h₂ hs
  refine ⟨?_,h₃⟩
  by_contra! hh
  exact (strict_two_large (by omega : 8645≤d) (Nat.mul_le_mul_right d hs₀) hh).ne h₃.symm

theorem aligned_flat_three (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hl : l%3=1) (hr' : r≠3) (hr'' : r≠4) :
    1666666<d ∧ mult 2 (3*d)=mult 2 d := by
  have he₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hm : (r*l)%3=r%3 := by rw [Nat.mul_mod,hl,mul_one,Nat.mod_mod]
  have ho := dvd_mul_of_dvd_right he₀ r
  have hx := (aligned_flat_lower h f he hb hd hr ht h₀).2
  have h₁ : ∃ y, r*l<y ∧ y<r*(l+1) ∧ ¬2∣y ∧ 3∣y := by
    rw [Nat.mul_succ]
    by_cases h : r%3=2
    · exact ⟨r*l+1,by omega,by omega,by omega,by omega⟩
    by_cases h' : r%3=0
    · exact ⟨r*l+3,by omega,by omega,by omega,by omega⟩
    exact ⟨r*l+5,by omega,by omega,by omega,by omega⟩
  obtain ⟨y,hy,hy',ho',hs⟩ := h₁
  obtain ⟨ha,hb'⟩ := hx y 3 hy hy' ho' hs le_rfl
  exact ⟨by omega,hb'⟩

end A211384Track20
#print axioms A211384Track20.aligned_flat_lower
#print axioms A211384Track20.aligned_flat_three
