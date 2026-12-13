import A211384ShiftCover

/-!
# Growth in every interval of length comparable to the square root

The estimates hold uniformly over the endpoint and the width of the
interval. They also apply at M = (p²−1)/q for any bounded positive q
dividing p−1, without a perfect-square condition on q.
-/

namespace A211384Shift
open Filter SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1600000

theorem uniform_interval (Q T : ℕ) (hQ : 0 < Q) :
    ∀ᶠ p : ℕ in atTop, ∀ M W : ℕ, p^2 ≤ Q*(M+1) → M < p^2 → p ≤ Q*W →
      (T*a p)^2 < a M ∨ T*a p < a M - a (M-W) := by
  let k := (T+4)*Q
  have hk : 4 ≤ k := le_trans (by omega : 4 ≤ T+4) (Nat.le_mul_of_pos_right _ hQ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shifted hk)
  filter_upwards [eventually_gt_atTop (Q*N)] with p hp M W h₁ h₂ h₃
  let n := M.sqrt+1
  have h₄ : M < n^2 := Nat.lt_succ_sqrt' M
  have h₅ : n ≤ p := Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr h₂)
  have h₆ : p ≤ Q*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact h₁.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      (show M+1 ≤ n^2 from h₄))
  have h₇ : N ≤ n := (Nat.le_of_mul_le_mul_left (hp.le.trans h₆) hQ)
  have h₈ : n^2-M ≤ 2*n := by
    have h := Nat.sqrt_le' M
    unfold n
    rw [add_sq]
    omega
  have h₉ : 2*n ≤ k*W := by
    rw [show k=(T+4)*Q from rfl,mul_assoc]
    exact Nat.mul_le_mul (by omega) (h₅.trans h₃)
  have h₁₀ : T*a p ≤ a (k*n) := by
    apply (A211384Box.multiples (by omega : 0 < p) T).trans
    apply increasing.monotone
    rw [show k=(T+4)*Q from rfl,mul_assoc]
    exact Nat.mul_le_mul (by omega) h₆
  exact (hN n h₇ M W (n^2-M) h₈ (by omega) h₉).imp
    (fun h => (Nat.pow_le_pow_left h₁₀ 2).trans_lt h) (h₁₀.trans_lt ·)

theorem quotient_window (Q T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c : ℕ, q ≤ Q → p-1 = q*c →
      (T*a p)^2 < a (c*(p+1)) ∨ T*a p < a (c*(p+1)) - a (c*p) := by
  filter_upwards [uniform_interval (Q+1) T (by omega),eventually_ge_atTop 3] with p h hp q c hq hc
  have h₀ : 0 < q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have h₃ : p ≤ (Q+1)*c := by
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_right c hq
    omega
  have h₄ : q*(c*(p+1))+1 = p^2 := by
    rw [← mul_assoc,← hc,Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have h₅ : c*(p+1) < p^2 := by have := Nat.le_mul_of_pos_left (c*(p+1)) h₂; omega
  have h₆ : p^2 ≤ (Q+1)*(c*(p+1)+1) := by
    rw [mul_add (Q+1),mul_one]
    have := Nat.mul_le_mul_right (c*(p+1)) (show q ≤ Q+1 by omega)
    omega
  have hw := h _ _ h₆ h₅ h₃
  rwa [show c*(p+1)-c=c*p by rw [mul_add,mul_one,Nat.add_sub_cancel]] at hw

theorem zero_growth (Q T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H R : ℕ, q ≤ Q → p-1 = q*c →
      a (p^2) = a p * (a (p-1)*H+1) →
      R*(a (c*(p+1)) - a (c*p)) = a (p-1) →
      ((T+1)*a p)^2 < a (c*(p+1)) ∧ T^2 < H := by
  filter_upwards [quotient_window Q (T+1),eventually_ge_atTop 3]
    with p hw hp q c H R hq hc ha hR
  have hy : 0 < a (p-1) := (Nat.zero_le _).trans_lt (increasing (by omega : 0 < p-1))
  have h₀ : 0 < R := Nat.pos_of_mul_pos_right (show 0 < R*(a (c*(p+1))-a (c*p)) by omega)
  have h₁ := Nat.le_mul_of_pos_left (a (c*(p+1))-a (c*p)) h₀
  have h₂ := increasing (show p-1 < p by omega)
  have h₃ : a p ≤ (T+1)*a p := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
  have h₄ := (hw q c hq hc).resolve_right (by omega)
  refine ⟨h₄,?_⟩
  have h₅ : c ≤ p-1 := hc.symm ▸ Nat.le_mul_of_pos_left c (show 0 < q by
    have := (show 0 < q*c by omega)
    exact Nat.pos_of_mul_pos_right this)
  have h₆ : c*(p+1) < p^2 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₅)
    rw [Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have h := h₄.trans (increasing h₆)
  rw [ha,mul_pow,mul_comm ((T+1)^2),sq (a p),mul_assoc] at h
  have hh := Nat.lt_of_mul_lt_mul_left h
  by_contra! he
  have hl := Nat.mul_le_mul_left (a (p-1)) he
  have hr := Nat.mul_le_mul_left (a (p-1)) (show T^2+1 ≤ (T+1)^2 by nlinarith)
  rw [mul_add,mul_one] at hr
  have := Nat.mul_le_mul_right ((T+1)^2) h₂.le
  omega

end A211384Shift

#print axioms A211384Shift.uniform_interval
#print axioms A211384Shift.zero_growth
