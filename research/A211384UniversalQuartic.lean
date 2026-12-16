import A211384UniversalGrowth

/-!
# Effective fourth powers

The interval estimate persists under backwards steps z ↦ ⌊(3z+6)/10⌋.
Its factor exceeds (7/2)^4. A starting interval of ratios up to 7/2
requires only monotonicity. Thus the result applies to arbitrarily many
steps with no rounding loss in the exponent.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n z u h d : ℕ}

theorem quartic_aux (hm : 600 ≤ m) (hz : m ≤ z) (hu : z ≤ 2^129) :
    (2*z)^4*a m ≤ (7*m)^4*a z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hc : 2*z≤7*m
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (increasing.monotone hz)
    let r := (3*z+6)/10
    have hr : m ≤ r := by unfold r; omega
    have h₀ := ih r (by unfold r;omega) hr (by unfold r;omega)
    have h₁ := effective (hm.trans hr) (show r ≤ 2^128 by unfold r;omega)
      (show 10*r≤3*z+6 by unfold r;omega)
    have h₂ : 7^4*a r ≤ 2^4*a z := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^4 by decide)
    calc
      _ = (2*(2*z))^4*a m := by ring
      _ ≤ (7*(2*r))^4*a m := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold r;omega) _)
      _ = 7^4*((2*r)^4*a m) := by ring
      _ ≤ 7^4*((7*m)^4*a r) := Nat.mul_le_mul_left _ h₀
      _ = (7*m)^4*(7^4*a r) := by ring
      _ ≤ (7*m)^4*(2^4*a z) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring

private theorem start (hm : 1 ≤ m) (hu : m < 600) :
    2000^4*a m ≤ m^4*a 2000 := by
  have h : ∀ i : Fin 600, 1 ≤ i.val → 2000^4*table5 i.val ≤ i.val^4*table5 2000 := by decide +kernel
  have h₁ := h ⟨m,hu⟩ hm
  change 2000^4*table5 m ≤ m^4*table5 2000 at h₁
  rwa [table_eq _ hm (by omega),table_eq _ (by decide) (by decide)] at h₁

theorem quartic (hm : 1 ≤ m) (hz : m ≤ z) (hl : 2000 ≤ z) (hu : z ≤ 2^129) :
    (2*z)^4*a m ≤ (7*m)^4*a z := by
  by_cases hh : 600 ≤ m
  · exact quartic_aux hh hz hu
  have h₀ := quartic_aux (by decide) hl hu
  have h₁ := start hm (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2000^4 by decide)
  calc
    _ = (2*z)^4*(2000^4*a m) := by ring
    _ ≤ (2*z)^4*(m^4*a 2000) := Nat.mul_le_mul_left _ h₁
    _ = m^4*((2*z)^4*a 2000) := by ring
    _ ≤ m^4*((7*2000)^4*a z) := Nat.mul_le_mul_left _ h₀
    _ = _ := by ring

theorem central (hn : 7 ≤ n) (hu : n ≤ 2^128) (hv : mult 2 n=2)
    (hr : 5*m≤3*n) : 216*a m < a n := by
  have hl := low_double hn hv
  by_cases hh : 2500000 ≤ m
  · have hs' : m ≤ 2^128 := by omega
    obtain ⟨ts,ht,h⟩ := covered hh hs'
    by_cases hx : n≤2*m
    · exact drop (by omega) ⟨ts,ht,widen h le_rfl (by omega)⟩ hx hv (by omega)
    exact (Nat.mul_le_mul_left _ (increasing.monotone
      (show m≤(n+1)/2 by omega))).trans_lt (drop_bound hn (by omega) hv)
  by_cases hx : n≤2*m
  · have h₁ : 600 ≤ m := by omega
    have h₂ (j d : ℕ) (hj : j≤n) (hd : m ≤ d)
        (hl : 0 < j) (hu : j≤5000000) (hd' : d≤2500000)
        (hc : 216*table5 d < readTerm j) : 216*a m < a n := by
      have h : readTerm j≠0 := by omega
      rw [table_eq _ (by omega) hd',readTerm_eq hl hu h] at hc
      exact (Nat.mul_le_mul_left _ (increasing.monotone hd)).trans_lt
        (hc.trans_le (increasing.monotone hj))
    by_cases hh' : n≤3500000
    · exact h₂ 2500000 2100000 (by omega) (by omega) (by decide) (by decide)
        (by decide) (by decide +kernel)
    exact h₂ 3500000 2500000 (by omega) (by omega) (by decide) (by decide)
      (by decide) (by decide +kernel)
  exact (Nat.mul_le_mul_left _ (increasing.monotone
      (show m≤(n+1)/2 by omega))).trans_lt (drop_bound hn (by omega) hv)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.quartic

#print axioms A211384Universal.Budget.central
