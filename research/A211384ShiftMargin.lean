import A211384ShiftQuotient

/-!
# Extending the growth estimate to q^401 ≤ p

The square-root relation p²−1=qM is stronger than p≤qn, where
n=floor(√M)+1. It gives q^801 ≤ n². Since n ≤ (4x(n))^800,
the admissible width n/x(n) is eventually smaller than the
length (p−1)/q and the quotient x(n)n/p grows by a power of p.
-/

namespace A211384Shift
open Filter SuperGrowth A211384Box A211384Vaughan
open OMA.S_oeis_a211384

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2000

private theorem iterate_power (r : ℕ) :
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

private theorem margin {p n q : ℕ} (hp : 0 < p) (hq : q^401 ≤ p)
    (h : p^2 ≤ q*n^2) :
    p^801 ≤ n^802 ∧ q^801 ≤ n^2 := by
  have h₁ := Nat.pow_le_pow_left h 401
  rw [mul_pow,← pow_mul,← pow_mul] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_right _ hq)
  have h₃ : 0 < q := Nat.pos_of_mul_pos_right ((pow_pos hp 2).trans_le h)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ']
    exact h₂
  apply Nat.le_of_mul_le_mul_left _ h₃
  rw [← pow_succ']
  have h₄ := Nat.pow_le_pow_left hq 2
  rw [← pow_mul] at h₄
  exact h₄.trans h

set_option exponentiation.threshold 650000 in
private theorem scale_room {p n q : ℕ} (hp : 0 < p) (hq : q^401 ≤ p)
    (h : p^2 ≤ q*n^2) (hx : n ≤ (4*x n)^800) :
    p^(641600+1) ≤ (4*(x n*n))^641600 := by
  have h₀ := (margin hp hq h).1
  have h₁ : n^801 ≤ (4*(x n*n))^800 := by
    rw [← mul_assoc,mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hx
  have h₂ := Nat.pow_le_pow_left h₀ 801
  have h₃ := Nat.pow_le_pow_left h₁ 802
  rw [← pow_mul,← pow_mul,mul_comm 802] at h₂
  rw [← pow_mul,← pow_mul] at h₃
  rw [show 801*801=641600+1 by decide] at h₂
  rw [show 800*802=641600 by decide] at h₃
  exact h₂.trans h₃

private theorem room_large {p e a : ℕ} (hp : 0 < p) (he : 0 < e) (h : p^(e+1) ≤ a^e)
    (hl : 400^e < p) : 400*p < a := by
  apply (Nat.pow_lt_pow_iff_left he.ne').mp
  rw [mul_pow]
  apply lt_of_lt_of_le _ h
  rw [pow_succ' p]
  exact Nat.mul_lt_mul_of_pos_right hl (pow_pos hp _)

private theorem room_small {p e a z : ℕ} (hp : 0 < p) (h : p^(e+1) ≤ a^e)
    (hz : 20 ≤ z) (hh : a < 20*z*p) : p ≤ z^(2*e) := by
  have h₀ := Nat.pow_le_pow_left hh.le e
  rw [mul_pow (20*z)] at h₀
  have h₁ := h.trans h₀
  rw [pow_succ' p] at h₁
  have hj := Nat.le_of_mul_le_mul_right h₁ (pow_pos hp _)
  rw [pow_mul]
  exact hj.trans (Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right _ hz) _)

theorem wide_enough {p n q c : ℕ} (_hp : 2 ≤ p) (hq : q^401 ≤ p)
    (hc : p-1 = q*c) (hn : n = (c*(p+1)).sqrt+1)
    (hlarge : 400^641600 < p) (hx : n ≤ (4*x n)^800) :
    2*n ≤ x n*c ∧ ∃ j : ℕ, 5^j*p ≤ x n*n ∧ p ≤ (5^j)^1283200 := by
  have h₀ : q*(c*(p+1))+1 = p^2 := by
    rw [← mul_assoc,← hc,Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have hq' : 0 < q := Nat.pos_of_mul_pos_right (by omega : 0 < q*c)
  have h₁ : c*(p+1) < n^2 := by rw [hn]; exact Nat.lt_succ_sqrt' _
  have h₂ : p^2 ≤ q*n^2 := by
    have := Nat.mul_lt_mul_of_pos_left h₁ hq'
    omega
  have h₃ := scale_room (by omega : 0 < p) hq h₂ hx
  have h₄ := room_large (by omega : 0 < p) (by decide : 0 < 641600) h₃ hlarge
  have h₅ : n^2 ≤ 4*(c*(p+1)) := by
    let m := (c*(p+1)).sqrt
    have hm : 0 < m := Nat.sqrt_pos.mpr (Nat.mul_pos
      (Nat.pos_of_mul_pos_left (by omega : 0 < q*c)) (by omega))
    have hle : n ≤ 2*m := by change n=m+1 at hn; omega
    apply (Nat.pow_le_pow_left hle 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
    calc
      _ = 2*n^2 := by ring
      _ ≤ 2*(4*(c*(p+1))) := Nat.mul_le_mul_left _ h₅
      _ = (8*(p+1))*c := by ring
      _ ≤ (x n*n)*c := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let j := Nat.log 5 (x n*n/p)
  let z := 5^j
  have h₆ : 0 < x n*n/p := Nat.div_pos (by omega) (by omega)
  have h₇ : x n*n/p < 5*z := by
    unfold z j
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₈ := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp h₇
  have h₉ : 4*(x n*n) < 20*z*p := by
    have := Nat.mul_lt_mul_of_pos_left h₈ (by decide : 0 < 4)
    rw [← mul_assoc 4 (5*z) p,← mul_assoc 4 5 z] at this
    exact this
  have h₁₀ : 20 ≤ z := by
    have hh : 400 < 20*z := Nat.lt_of_mul_lt_mul_right (h₄.trans h₉)
    omega
  refine ⟨j,(Nat.le_div_iff_mul_le (by omega : 0 < p)).mp
    (Nat.pow_log_le_self 5 h₆.ne'),?_⟩
  rw [show 1283200=2*641600 by decide]
  exact room_small (by omega : 0 < p) h₃ h₁₀ h₉

theorem sharp_window (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c : ℕ, q^401 ≤ p → p-1 = q*c →
      (p^D*a p)^2 < a (c*(p+1)) ∨ p^D*a p < a (c*(p+1)) - a (c*p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (variable_window.and x_bound)
  filter_upwards [eventually_gt_atTop (N^2),eventually_gt_atTop (400^641600),
    eventually_ge_atTop 3,iterate_power (1283200*D)] with p hp hL hp3 hi q c hq hc
  let M := c*(p+1)
  let n := M.sqrt+1
  have h₀ : 0 < c := Nat.pos_of_mul_pos_left (show 0 < q*c by omega)
  have h₁ : M < n^2 := Nat.lt_succ_sqrt' M
  have h₂ : N ≤ n := by
    have h₃ : p+1 ≤ M := Nat.le_mul_of_pos_left _ h₀
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  obtain ⟨hw,hx⟩ := hN n h₂
  obtain ⟨hw',j,hj,hb⟩ := wide_enough (by omega : 2 ≤ p) hq hc (rfl : n=M.sqrt+1) hL hx
  have h₄ : n^2 ≤ M+2*n := by
    have h := Nat.sqrt_le' M
    unfold n
    rw [add_sq]
    omega
  have h₅ : p^D*a p ≤ a (x n*n) := by
    have h := Nat.pow_le_pow_left hb D
    rw [← pow_mul] at h
    exact (Nat.mul_le_mul_right _ h).trans ((hi j).trans (increasing.monotone hj))
  have h₆ := (hw M c h₁.le h₄ hw').imp
    (fun h => (Nat.pow_le_pow_left h₅ 2).trans_lt h) (h₅.trans_lt ·)
  rwa [show M-c=c*p by unfold M; rw [mul_add,mul_one,Nat.add_sub_cancel]] at h₆

theorem sharp_growth (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H : ℕ, q^401 ≤ p → p-1 = q*c →
      a (p^2) = a p*(a (p-1)*H+1) → H ≤ p^(2*D) →
      p^D*a p < a (c*(p+1))-a (c*p) := by
  filter_upwards [sharp_window D,eventually_ge_atTop 3] with p hw hp q c H hq hc ha hH
  have h₀ := increasing (show p-1 < p by omega)
  have h₁ : a (p^2) ≤ (p^D*a p)^2 := by
    rw [ha,mul_pow,mul_comm ((p^D)^2),sq (a p),mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm 2 D,pow_mul] at hH
    have h₂ := Nat.mul_le_mul_left (a (p-1)) hH
    have h₃ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos (pow_pos (show 0 < p by omega) D) 2)
    omega
  have h₂ : c ≤ p-1 := hc.symm ▸ Nat.le_mul_of_pos_left c (show 0 < q by
    exact Nat.pos_of_mul_pos_right (by omega : 0 < q*c))
  have h₃ : c*(p+1) ≤ p^2 := by
    apply (Nat.mul_le_mul_right _ h₂).trans
    rw [Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    omega
  exact (hw q c hq hc).resolve_left ((increasing.monotone h₃).trans h₁).not_gt

end A211384Shift

#print axioms A211384Shift.sharp_growth
