import A211384ShiftVariable

/-!
# Growth in shorter intervals with unrestricted endpoints

Write x(n) = floor(sqrt(k(n))). For n sufficiently large,
n ≤ (4x(n))^800. If Q^1601 ≤ p ≤ Qn, then Q² ≤ 4x(n).
Consequently x(n)n/p is large enough to iterate fivefold growth
and beat any fixed power of p.
-/

namespace A211384Shift
open Filter SuperGrowth A211384Box A211384Vaughan
open OMA.S_oeis_a211384

set_option maxHeartbeats 2100000
set_option exponentiation.threshold 3000

private theorem iterate_five (r : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, (5^j)^r * a p ≤ a (5^j*p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fivefold (5^r))
  filter_upwards [eventually_ge_atTop N] with p hp
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hN (5^j*p) (hp.trans (Nat.le_mul_of_pos_left p (by positivity)))
    rw [pow_succ', mul_pow, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans h.le

theorem x_bound :
    ∀ᶠ n : ℕ in atTop, n ≤ (4*x n)^800 := by
  filter_upwards [x_pos,k_pos,scale_pos] with n hx hk hK
  have hk' : k n ≤ (2*x n)^2 := by
    apply (Nat.lt_succ_sqrt' (k n)).le.trans
    exact Nat.pow_le_pow_left (by change x n + 1 ≤ 2*x n; omega) 2
  have hu : n ≤ (4*k n)^400 := by exact_mod_cast k_upper hk hK
  have h₁ : 4*k n ≤ (4*x n)^2 := by
    apply (Nat.mul_le_mul_left 4 hk').trans
    exact le_of_eq (by ring)
  rw [show 800 = 2*400 by decide,pow_mul]
  exact hu.trans (Nat.pow_le_pow_left h₁ _)

private theorem room {p n Q : ℕ} (hx : 16000000 ≤ x n) (hQ : 0 < Q)
    (h₁ : Q^1601 ≤ p) (h₂ : p ≤ Q*n) (h₃ : n ≤ (4*x n)^800) :
    4*Q ≤ x n ∧ ∃ j : ℕ, 5^j * p ≤ x n*n ∧ p ≤ (5^j)^2403 := by
  have h₄ : Q^1600 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hQ
    rw [← pow_succ']
    exact h₁.trans h₂
  have h₅ : Q^2 ≤ 4*x n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 800 ≠ 0)).mp
    rw [← pow_mul]
    exact h₄.trans h₃
  have h₆ : 4*Q ≤ x n := by
    by_contra! h
    have h₇ := Nat.pow_le_pow_left h.le 2
    nlinarith
  let j := Nat.log 5 (x n/Q)
  let z := 5^j
  have h₇ : x n/Q < 5*z := by
    unfold z j
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₈ : x n < 5*z*Q := (Nat.div_lt_iff_lt_mul hQ).mp h₇
  have h₉ : x n ≤ 100*z^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x n)
    calc
      _ ≤ (5*z*Q)^2 := by rw [← sq]; exact Nat.pow_le_pow_left h₈.le 2
      _ = 25*z^2*Q^2 := by ring
      _ ≤ 25*z^2*(4*x n) := Nat.mul_le_mul_left _ h₅
      _ = _ := by ring
  have h₁₀ : 400 ≤ z := by
    by_contra! h
    have := Nat.pow_le_pow_left (show z ≤ 399 by omega) 2
    omega
  have h₁₁ : 4*x n ≤ z^3 := by
    rw [pow_succ']
    exact (show 4*x n ≤ 400*z^2 by omega).trans (Nat.mul_le_mul_right _ h₁₀)
  refine ⟨h₆,j,?_,?_⟩
  · have hpos : 0 < x n/Q := Nat.div_pos (by omega) hQ
    have h₁₂ := (Nat.le_div_iff_mul_le hQ).mp (Nat.pow_log_le_self 5 hpos.ne')
    exact (Nat.mul_le_mul_left _ h₂).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h₁₂)
  · have h₁₂ : p ≤ (4*x n)^801 := by
      rw [pow_succ']
      exact h₂.trans (Nat.mul_le_mul (by omega) h₃)
    rw [show 2403=3*801 by decide,pow_mul]
    exact h₁₂.trans (Nat.pow_le_pow_left h₁₁ _)

theorem polynomial_interval (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q M W : ℕ, 0 < Q → Q^1601 ≤ p →
      p^2 ≤ Q*(M+1) → M < p^2 → p ≤ 2*Q*W →
      (p^D*a p)^2 < a M ∨ p^D*a p < a M - a (M-W) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((variable_window.and x_bound).and
    (x_atTop.eventually (eventually_ge_atTop 16000000)))
  filter_upwards [eventually_gt_atTop (N^2),iterate_five (2403*D)]
    with p hp hi Q M W hQ hq h₁ h₂ h₃
  let n := M.sqrt+1
  have h₄ : M < n^2 := Nat.lt_succ_sqrt' M
  have h₅ : n ≤ p := Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr h₂)
  have h₆ : p ≤ Q*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact h₁.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      (show M+1 ≤ n^2 from h₄))
  have h₇ : N ≤ n := by
    have ht : p ≤ M+1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
      rw [← sq]
      exact h₁.trans (Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide : 1601 ≠ 0) _).trans hq))
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  obtain ⟨⟨hw,hx⟩,hx'⟩ := hN n h₇
  obtain ⟨h₈,j,hj,hb⟩ := room hx' hQ hq h₆ hx
  have h₉ : n^2 ≤ M+2*n := by
    have h := Nat.sqrt_le' M
    unfold n
    rw [add_sq]
    omega
  have h₁₀ : 2*n ≤ x n*W := by
    have h := Nat.mul_le_mul_right W h₈
    rw [mul_assoc] at h₃ h
    omega
  have h₁₁ : p^D*a p ≤ a (x n*n) := by
    have h := Nat.pow_le_pow_left hb D
    rw [← pow_mul] at h
    exact (Nat.mul_le_mul_right _ h).trans ((hi j).trans (increasing.monotone hj))
  exact (hw M W h₄.le h₉ h₁₀).imp
    (fun h => (Nat.pow_le_pow_left h₁₁ 2).trans_lt h) (h₁₁.trans_lt ·)

end A211384Shift

#print axioms A211384Shift.polynomial_interval
