import A211384Track22RecoverPriorStrip

/-!
# Fixed thresholds for growth from arbitrary multipliers before a first decrease
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem prior_power_window (m c d : ℕ) (hd : 0 < d) :
    ∀ᶠ z : ℕ in atTop, ∀ n p k, Prior n → p*z ≤ n → 0 < k →
      3^k*(d+1) ≤ p*d → (c*z^m)^k < Q p z^(m+1) := by
  filter_upwards [prior_record m c d hd,eventually_ge_atTop 1] with z hz he
  intro n p k h hn hk hp
  obtain ⟨i,hi,hl,hq⟩ := hz
  have hs : 3^k*(z+i) ≤ p*z := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 3^k*(d*z+d*i) := by ring
      _ ≤ 3^k*(d*z+z) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)
      _ = 3^k*(d+1)*z := by ring
      _ ≤ p*d*z := Nat.mul_le_mul_right _ hp
      _ = _ := by ac_rfl
  have hh : Q 3 i^k ≤ Q p z := by
    apply Nat.le_of_mul_le_mul_right _ (positive he)
    rw [quot]
    exact prior_separated h (by omega) he hs hn
  refine (Nat.pow_lt_pow_left hq hk.ne').trans_le ?_
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left hh _

theorem prior_prefix_power (m c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → p*z ≤ n →
      3^(m+1) < p → c*z^m < Q p z := by
  filter_upwards [prior_power_window m c (3^(m+1)) (by positivity)] with z hz
  intro n p h hn hp
  apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero m)).mp
  exact hz _ _ _ h hn (Nat.succ_pos _) ((Nat.mul_le_mul_left _ hp).trans_eq
    (Nat.mul_comm ..))

theorem prior_prefix_variable (m c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n p, Prior n → p*z ≤ n → 4 ≤ p →
      (c*z^m)^(Nat.log 3 (3*p/4)) < Q p z^(m+1) := by
  filter_upwards [prior_power_window m c 3 (by decide)] with z hz
  intro n p h hn hp
  apply hz n p _ h hn
  · exact Nat.le_log_of_pow_le (by decide) (by rw [Nat.pow_one];omega)
  have hc := Nat.pow_log_le_self 3 (by omega : 3*p/4 ≠ 0)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_power_window
#print axioms A211384Rounding.LastFall.prior_prefix_power
#print axioms A211384Rounding.LastFall.prior_prefix_variable
