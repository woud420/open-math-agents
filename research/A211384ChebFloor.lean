import Mathlib

/-!
# An elementary three-halves prime interval

The factorial quotient at 30m, 15m, 10m, 6m and m gives the first
Chebyshev weight. Its value is zero or one on each prime power, and
is one on the entire top sixth through the endpoint.
-/

noncomputable section
namespace A211384Cheb
open Finset Real Chebyshev ArithmeticFunction
set_option maxHeartbeats 2400000

def fac (m : ℕ) : ℝ := Real.log (m.factorial : ℝ)

theorem fac_sum (m b : ℕ) (hb : m ≤ b) :
    fac m = ∑ i ∈ Ioc 0 b, (↑(m/i) : ℝ)*Λ i := by
  induction m with
  | zero => simp [fac]
  | succ m ih =>
    have hu : (m+1).divisors ⊆ Ioc 0 b := by
      intro i hi
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hb⟩
    have he : fac (m+1) = fac m + Real.log (↑(m+1:ℕ)) := by
      unfold fac
      rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
    have hf : (Ioc 0 b).filter (· ∈ (m+1).divisors) = (m+1).divisors :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr hu)
    rw [he, ih (by omega), ← vonMangoldt_sum, ← hf, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Nat.mem_divisors, and_iff_left (by omega : m+1≠0)]
    by_cases h : i ∣ m+1
    · rw [if_pos h,Nat.succ_div_of_dvd h, Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [if_neg h,Nat.succ_div_of_not_dvd h,add_zero]

def weight (m : ℕ) := fac (30*m) - fac (15*m) - fac (10*m) - fac (6*m) + fac m

private theorem floor_rule (t : ℕ) :
    let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
    0 ≤ w ∧ w ≤ 1 ∧ (1 ≤ t → t < 6 → w=1) := by
  dsimp
  omega
private theorem factor (m i : ℕ) :
    let x (j : ℕ) := (↑((j*m)/i) : ℝ)*Λ i
    let y := x 30 - x 15 - x 10 - x 6 + (↑(m/i) : ℝ)*Λ i
    y ≤ Λ i ∧ (5*m < i → i ≤ 30*m → y = Λ i) ∧ 0 ≤ y := by
  let t := 30*m/i
  let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
  have a : t/2=15*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=2*(15*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have b : t/3=10*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=3*(10*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have c : t/5=6*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=5*(6*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have d : t/30=m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=30*(m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨h₀,h₁,h₂⟩ := floor_rule t
  have he : (w:ℝ)*Λ i = (↑(30*m/i):ℝ)*Λ i - (↑(15*m/i):ℝ)*Λ i -
      (↑(10*m/i):ℝ)*Λ i - (↑(6*m/i):ℝ)*Λ i + (↑(m/i):ℝ)*Λ i := by
    unfold w
    rw [a,b,c,d]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    unfold t
    ring
  dsimp
  rw [← he]
  refine ⟨mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (show w ≤ 1 from h₁)),?_,
    mul_nonneg (by exact_mod_cast (show 0 ≤ w from h₀)) vonMangoldt_nonneg⟩
  intro hi hi'
  have hl : 1 ≤ t := Nat.div_pos hi' (by omega)
  have hu : t < 6 := (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by omega)
  rw [show w = 1 from h₂ hl hu,Int.cast_one,one_mul]

theorem cheb (m : ℕ) :
    weight m ≤ ψ (30*m:ℕ) ∧ ψ (30*m:ℕ) ≤ weight m + ψ (5*m:ℕ) := by
  have h : ψ (5*m:ℕ) = ∑ i ∈ Ioc 0 (30*m), if i ≤ 5*m then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,← sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    omega
  rw [h,psi,Nat.floor_natCast,weight,fac_sum _ _ (le_refl (30*m)),fac_sum _ (30*m) (by omega),
    fac_sum _ (30*m) (by omega),fac_sum _ (30*m) (by omega),fac_sum _ (30*m) (by omega),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine ⟨sum_le_sum fun i _ => (factor m i).1,sum_le_sum fun i hi => ?_⟩
  by_cases h : i ≤ 5*m
  · rw [if_pos h]
    exact le_add_of_nonneg_left (factor m i).2.2
  rw [if_neg h,add_zero]
  exact ((factor m i).2.1 (by omega) (mem_Ioc.mp hi).2).ge

end A211384Cheb
