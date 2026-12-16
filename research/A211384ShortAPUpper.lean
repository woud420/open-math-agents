import A211384ShortAPLog

/-!
# The prime mass in the class one modulo 16380
-/
noncomputable section
namespace A211384Short
open Finset Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

variable {m : ℕ}

/-- The logarithmic mass in this class is at most one six-thousandth
of the left endpoint, including the right endpoint of the interval. -/
theorem ap_upper (hm : 2^127 ≤ m) :
    ∑ p ∈ (Ioc m (10*m/9)).filter (fun p => p.Prime ∧ p%16380=1), log p
      ≤ (m:ℝ)/6000 := by
  let n := m/147420+3
  let b := m/16380
  let S := (Ioc m (10*m/9)).filter (fun p => p.Prime ∧ p%16380=1)
  have h₀ : 1000000000 ≤ m := (by decide : 1000000000≤2^127).trans hm
  have h₁ (i : ℕ) (hi : i ∈ range n) : 16380*(b+i)+1 ≤ 2*m := by
    rw [mem_range] at hi
    unfold n at hi
    unfold b
    omega
  have h₂ (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ n<p ∧ ∃ i ∈ range n, 16380*(b+i)+1=p := by
    obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hp).imp_left mem_Ioc.mp
    refine ⟨hp,by unfold n;omega,p/16380-b,mem_range.mpr ?_,?_⟩
    · unfold n b
      omega
    unfold b
    omega
  have hl : log ((2:ℝ)^33)+1 ≤ 24 := by
    rw [log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hn : 144000*n ≤ m := by unfold n;omega
  have hn' : 144000*(n:ℝ) ≤ m := by exact_mod_cast hn
  have hu := ap_log (A:=2^33) (by decide : 0<16380) h₁ h₂
    (by unfold n;norm_num;omega) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hu
  change ∑ p ∈ S, log p ≤ (m:ℝ)/6000
  linarith only [hu,hn',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n)]

end A211384Short
#print axioms A211384Short.ap_upper
