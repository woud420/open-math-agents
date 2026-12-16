import A211384GrowthTripleSmaller

/-!
# Simultaneous consequences for both odd primes
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


/-- A smaller all-odd triple at which the balance ratio falls below one. -/
def OddLoss (N : ℕ) : Prop :=
  ∃ x y, 1<x ∧ 1<y ∧ ¬2∣x ∧ ¬2∣y ∧ 3*x*y<N ∧ ¬Balanced 3 x y

theorem loss (_hq : 3≤q) (_hr : 3≤r)
    (hl : ∃ x y, 4*r≤3*x ∧ 2*x≤3*r ∧ 3*q≤4*y ∧ 9*y<8*q ∧
      ¬2∣x ∧ ¬2∣y ∧ ¬Balanced 3 x y) :
    OddLoss (2*(2*q*r)) := by
  obtain ⟨x,y,hx,hx',hy,hy',h₀,h₁,hb⟩ := hl
  have h₂ := Nat.mul_lt_mul_of_pos_left hy' (show 0<2*x by omega)
  have h₃ := Nat.mul_le_mul_right (8*q) hx'
  exact ⟨x,y,by omega,by omega,h₀,h₁,by nlinarith only [h₂,h₃],hb⟩

theorem both (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) :
    Decrease (2*(2*q*r)) ∨ OddLoss (2*(2*q*r)) ∨
    (3125000000000 < 2*q*r ∧ 1250000 < q ∧
      72*mult 2 (2*q) < mult 2 q ∧ 72*mult 2 (2*r) < mult 2 r) := by
  by_cases he : Decrease (2*(2*q*r))
  · exact .inl he
  right
  by_cases hb : Balanced 3 q r
  · rcases ((smaller_severe hq hr hq₀ hqr hv).resolve_left he).resolve_left
        (not_not.mpr hb) with h|⟨h₀,h₁⟩
    · rw [mul_right_comm 2 q r]
      exact .inl (loss (by omega) hq₀ h)
    rcases ((severe hq hr hq₀ hqr hv).resolve_left he).resolve_left
        (not_not.mpr hb) with h|h₂
    · exact .inl (loss hq₀ (by omega) h)
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₀)
      (show 1250001≤r by omega)
    exact .inr ⟨by omega,h₀,h₁,h₂⟩
  have := hq.eq_two_or_odd
  have := hr.eq_two_or_odd
  exact .inl ⟨q,r,by omega,by omega,by omega,by omega,by
    rw [mul_assoc 3,mul_assoc 2]; have := Nat.mul_pos hq.pos hr.pos;omega,hb⟩

end A211384GrowthTriple
#print axioms A211384GrowthTriple.both
