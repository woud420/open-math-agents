import A211384Jump17First
import A211384ProngClimb

/-!
# Greedy structure at the earliest shortened interval
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {n p q x y z t L H C b c m : ℕ}

theorem First.prior (hf : First m) (hx : 8≤x) (hl : x< m) : 3 ≤ mult 2 x := by
  have hh := (hf.lower x hx hl).trans_lt (increasing (show 2*x-2<2*x by omega))
  rw [mult_eq] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem First.jump (hf : First m) :
    3*a (m-1)<2*a m ∧ (a m=M m ∨ a m=2*M m ∧ mult 2 (m-1)=3) := by
  have hm := hf.large
  have h := Nat.mul_le_mul_right (a (m-1)) (hf.prior (x:=m-1) (by omega) (by omega))
  have hh := hf.short
  rw [show 2*m-2=2*(m-1) by omega,mult_eq] at hh
  have hj := h.trans_lt hh
  refine ⟨hj,?_⟩
  rcases low_multiplier (by omega) hj with h₀|h₀
  · exact .inl h₀
  refine .inr ⟨h₀,?_⟩
  have h₁ := greedy m (by omega)
  have ht : mult 2 (m-1)<4 := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (m-1) * a (m-1)<4*a (m-1) by omega)
  have := hf.prior (x:=m-1) (by omega) (by omega)
  omega

theorem First.not_power (hf : First m) (hp : p.Prime) (k : ℕ) : m≠p^k :=
  no_power (by have := hf.large;omega) hf.jump.1 p k hp

theorem First.recovery (hf : First m) (hp : 2≤p) (hx : 8≤x) (hx₁ : p*(x-1)< m) (hx₂ : m≤p*x) :
    ∃ d, 1<d ∧ x<d ∧ d≤2*x-2 ∧ m<p*d ∧ p*d≤2*m-2 ∧
      mult p d < mult p (d-1) ∧
      a (d-1) < mult p d * (a d-a (d-1)) ∧
      a (d-1) < mult p d * M d := by
  have hs := hf.scale hp hx hx₁ hx₂
  have hs₀ := hs.1
  have hl : ∃ d, x<d ∧ d≤2*x-2 ∧ mult p d < mult p (d-1) := by
    by_contra! h
    have hi : ∀ z, x≤z → z≤2*x-2 → mult p x ≤ mult p z := by
      intro z hz
      induction z, hz using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ z hz ih =>
        intro hh
        exact (ih (by omega)).trans (by simpa using h (z+1) (by omega) hh)
    exact hs.2.not_ge (hi _ (by omega) (by omega))
  obtain ⟨d,hd,hu,hv⟩ := hl
  have hm := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) (show 0<p by omega))
  rw [mult_eq p (d-1),mult_eq p d] at hm
  have ht := (Nat.mul_le_mul_right (a (d-1)) hv).trans_lt hm
  have hs : a (d-1) < mult p d*(a d-a (d-1)) := by
    rw [Nat.mul_sub]
    rw [Nat.succ_mul] at ht
    omega
  exact ⟨d,by omega,hd,hu,hx₂.trans_lt (Nat.mul_lt_mul_of_pos_left hd (by omega)),
    (Nat.mul_le_mul_left p hu).trans hs₀,hv,hs,hs.trans_le (Nat.mul_le_mul_left _ (greedy d (by omega)))⟩

end A211384Jump17
#print axioms A211384Jump17.First.prior
#print axioms A211384Jump17.First.jump
#print axioms A211384Jump17.First.not_power
#print axioms A211384Jump17.First.recovery
