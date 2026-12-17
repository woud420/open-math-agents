import A211384AP19Sum

/-!
# A logarithmic sum with a periodic coefficient of mean zero
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 (base rep pick offset pick_rep pick_add)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {r : Row} {L : List Row} {z : ℕ}

def R (r : Row) (n i : ℕ) : ℝ := (r.entry n i:ℝ) - offset

theorem Good.stepReal (h : Good r) (n i : ℕ) :
    R r (n+1) i = R r n i + R r 1 ((n+1)*i) := by
  have h₀ : (r.entry (n+1) i : ℝ) + offset =
      r.entry n i + (r.entry 1 ((n+1)*i):ℝ) := by exact_mod_cast h.step n i
  unfold R
  linarith

theorem Good.small (h : Good r) (n i : ℕ) : |R r n i| ≤ (offset:ℝ) := by
  have h₀ : (r.entry n i:ℝ) ≤ 2*(offset:ℝ) := by
    exact_mod_cast (show r.entry n i ≤ 2*offset by have := h.bound n i;have := h.2.2.2.1;omega)
  unfold R
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (r.entry n i)],by linarith⟩

def charge (r : Row) : ℕ → ℝ
  | 0 => 0
  | m+1 => charge r m + R r 1 (m+1)*log (m+1:ℕ)

theorem charge_bound (h : Good r) (m : ℕ) : |charge r m| ≤ 2*(offset:ℝ)*log m := by
  have h₀ : |charge r m - R r m 1 * log m| ≤ (offset:ℝ)*log m := by
    induction m with
    | zero => simp [charge]
    | succ m ih =>
      have hl : log m ≤ log (m+1:ℕ) := by
        by_cases h' : m=0
        · simp [h']
        exact log_le_log (by positivity) (by push_cast;linarith)
      have hu := mul_le_mul_of_nonneg_right (h.small m 1) (sub_nonneg.mpr hl)
      rw [← abs_of_nonneg (sub_nonneg.mpr hl),←abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)] at hu
      rw [charge,h.stepReal m 1,mul_one,show charge r m+R r 1 (m+1)*log (m+1:ℕ) -
        (R r m 1 + R r 1 (m+1))*log (m+1:ℕ) =
        (charge r m-R r m 1*log m)-R r m 1*(log (m+1:ℕ)-log m) by ring]
      exact (abs_sub ..).trans ((add_le_add ih hu).trans_eq (by ring))
  have h₁ := mul_le_mul_of_nonneg_right (h.small m 1) (log_natCast_nonneg m)
  rw [← abs_of_nonneg (log_natCast_nonneg m),←abs_mul,abs_of_nonneg (log_natCast_nonneg m)] at h₁
  have h₂ := (abs_sub_abs_le_abs_sub (charge r m) (R r m 1 * log m)).trans h₀
  linarith

theorem charge_formula (h : Good r) (m b : ℕ) (hb : m≤b) :
    charge r m = ∑ i ∈ Ioc 0 b, R r (m/i) i*Λ i := by
  induction m with
  | zero => simp [charge,R,h.zero]
  | succ m ih =>
    have hu : (m+1).divisors ⊆ Ioc 0 b := by
      intro i hi
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hb⟩
    have hf : (Ioc 0 b).filter (· ∈ (m+1).divisors) = (m+1).divisors :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr hu)
    rw [charge, ih (by omega), ←vonMangoldt_sum, ←hf, sum_filter, mul_sum, ←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Nat.mem_divisors, and_iff_left (by omega : m+1≠0)]
    by_cases h₀ : i ∣ m+1
    · have he := h.stepReal (m/i) i
      rw [←Nat.succ_div_of_dvd h₀,Nat.div_mul_cancel h₀] at he
      rw [if_pos h₀,he]
      ring
    rw [if_neg h₀,Nat.succ_div_of_not_dvd h₀,mul_zero,add_zero]

end A211384AP19
#print axioms A211384AP19.charge_bound
#print axioms A211384AP19.charge_formula
