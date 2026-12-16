import A211384SuperTripleFirst

/-!
# Large quotient decreases force either many earlier losses or a large greedy step
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

/-- A loss by an additional factor C² forces a growth factor above C
at one of the two input indices. -/
theorem spike (hd : 0<d) (hy : 0<y) (ht : 0<t) (hl : t≤d)
    (he : ¬Loss x y B t) (hf : Loss x y (B*C^2) d) :
    C*a (x*t) < a (x*d) ∨ C*a (y*t) < a (y*d) := by
  by_contra! hh
  have h₀ := not_lt.mp (mt (loss_iff ht hy).mpr he)
  have h₁ := (loss_iff hd hy).mp hf
  have h₂ := Nat.mul_le_mul (increasing.monotone (Nat.mul_le_mul_left (x*y) hl))
    (increasing.monotone hl)
  apply h₁.not_ge
  calc
    _ ≤ C*a (x*t)*(C*a (y*t)) := Nat.mul_le_mul hh.1 hh.2
    _ = C^2*(a (x*t)*a (y*t)) := by ring
    _ ≤ C^2*(B*a (x*y*t)*a t) := Nat.mul_le_mul_left _ h₀
    _ = B*C^2*(a (x*y*t)*a t) := by ring
    _ ≤ B*C^2*(a (x*y*d)*a d) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

theorem step {m n : ℕ} (hm : m≤n) (hs : C^(n-m)*a m < a n) :
    ∃ i, m < i ∧ i≤n ∧ C*a (i-1)<a i := by
  induction n, hm using Nat.le_induction with
  | base => simp at hs
  | succ n hn ih =>
    by_cases h : C*a n < a (n+1)
    · exact ⟨n+1,by omega,le_rfl,by simpa using h⟩
    obtain ⟨i,h₁,h₂,h₃⟩ := ih (by
      rw [show n+1-m=n-m+1 by omega,pow_succ',mul_assoc] at hs
      exact lt_of_not_ge fun hh => (not_lt.mp h).not_gt
        ((Nat.mul_le_mul_left C hh).trans_lt hs))
    exact ⟨i,h₁,by omega,h₃⟩

/-- At such a step the greedy multiplier is one and the new term
is exactly the lcm. -/
theorem step_lcm (hc : 2≤C) (hi : 3≤t) (hs : C*a (t-1)<a t) :
    a t=M t ∧ C*a (t-1)<M t := by
  have h : a t=(a (t-1)/M t+1)*M t := recurrence _ hi
  have h₀ := Nat.div_mul_le_self (a (t-1)) (M t)
  have h₁ := Nat.mul_le_mul_right (a (t-1)) hc
  rw [add_mul,one_mul] at h
  have h₂ : a (t-1) < M t := by omega
  rw [Nat.div_eq_of_lt h₂,zero_mul,zero_add] at h
  exact ⟨h,h ▸ hs⟩

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.spike
#print axioms SuperGrowth.Triple.step
#print axioms SuperGrowth.Triple.step_lcm
