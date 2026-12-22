import A211384Track22FinitePowerProductOdd

/-!
# The jump bound at every power inside one unit step

When Q_p(p^k)>X the bound follows from the greedy recurrence.
Equality uses the previous jump. The coprimality needed at
each stage holds simultaneously at any unit step at p^m.
-/

namespace A211384Rounding.PowerLoss

variable {p m k n : ℕ}

theorem power_coprime (hp : p.Prime) (hu : a (p^m) = a (p^m-1)+1)
    (hkm : k ≤ m) : (a (p^k)).Coprime (a (p-1)) :=
  prev_coprime hu (Nat.pow_dvd_pow p hkm) (prime_power_minus hp.one_lt m)

theorem power_index (hp : 1 < p) (hk : 2 ≤ k) : p < p^k := by
  simpa using Nat.pow_lt_pow_right hp (show 1 < k by omega)

theorem unit_power_gap (hp : p.Prime) (hl : 3 ≤ p)
    (hu : a (p^m) = a (p^m-1)+1) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (a p+1)*(a (p^k)-a (p^k-1)) ≤ a (p^k) ∨ k=1 := by
  induction k,hk using Nat.le_induction with
  | base => exact .inr rfl
  | succ k hk ih =>
    left
    have hh := ih (by omega)
    have hc := power_coprime hp hu (show k ≤ m by omega)
    have hn : 3 ≤ p*p^k := hl.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos))
    have hg := step_le hn
    rw [power_modulus (prime_iff.mpr hp)] at hg
    have h₁ := single_chain hp hl hu (show k+1 ≤ m by omega)
    rw [pow_one,pow_succ',Nat.mul_comm (a (p^k)),← quot] at h₁
    have h₂ := Nat.le_of_mul_le_mul_right h₁ (positive (Nat.pow_pos hp.pos))
    rw [pow_succ']
    rcases h₂.eq_or_lt with hq|hq
    · have h₃ : a (p*p^k) = a p*a (p^k) := by rw [←quot,←hq]
      by_cases he : k=1
      · subst k
        rw [pow_one] at h₃ ⊢
        have hv := sq_jump hp.one_lt (by decide : 0 < 1)
          (hp.one_lt.trans (above hp.one_lt)) (by rw [Nat.one_mul])
          (by rw [prime_step (prime_iff.mpr hp) hl,Nat.add_sub_cancel,Nat.one_mul])
          (by rw [Nat.one_mul,sq p,sq (a p),h₃])
        rw [sq p] at hv
        have := Nat.mul_le_mul_left (a p) (show 2 ≤ a p by have := above hp.one_lt;omega)
        have := above hp.one_lt
        rw [show a (p*p)-a (p*p-1)=1 by omega,Nat.mul_one]
        omega
      have h₄ := hh.resolve_right he
      have h₅ := (previous_exact hp hl (power_index hp.one_lt (by omega)) hc h₃ h₄).2
      apply le_trans (Nat.mul_le_mul_left _ h₅.le)
      rw [Nat.mul_left_comm,h₃]
      exact Nat.mul_le_mul_left _ h₄
    · refine le_trans (Nat.mul_le_mul_left _ (show
        a (p*p^k)-a (p*p^k-1) ≤ a (p^k) by omega)) ?_
      rw [←quot]
      exact Nat.mul_le_mul_right _ hq

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.unit_power_gap
