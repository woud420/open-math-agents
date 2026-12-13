import A211384WideJointMass
import A211384Weights

/-!
# The total cost of all small index divisors in an arbitrary interval

There are at most p(2+log p) pairs (n,d) with b≤n<b+p,
1≤d≤p and d dividing n. This counts inherited contributions across
all terms, with repetitions.
-/

namespace A211384Wide
open A211384ABC Finset OMA.S_oeis_a211384
set_option maxHeartbeats 1800000

def early (n p : ℕ) := (Ioc 0 p).filter (fun d => d∣n)

theorem multiple_count {b p d : ℕ} (hb : 0<b) (hd : 0<d) :
    (#{n∈Ico b (b+p) | d∣n}:ℝ) ≤ (p:ℝ)/d+1 := by
  have h := Sieve.good_empty (b-1) p 0 (le_refl 0) d ⟨hd,by simp⟩
  have h₀ : Ioc (b-1) (b-1+p)=Ico b (b+p) := by
    ext i
    simp only [mem_Ioc,mem_Ico]
    omega
  unfold Sieve.err Sieve.count Sieve.main Sieve.density at h
  simp only [prod_empty,zero_mul,zero_add,mul_one,h₀,notMem_empty,IsEmpty.forall_iff,
    implies_true,and_true] at h
  linarith only [(abs_le.mp h).2]

theorem early_count {b p : ℕ} (hb : 0<b) (hp : 1≤p) :
    (∑ n∈Ico b (b+p), (#(early n p):ℝ)) ≤ p*(2+Real.log p) := by
  have h₀ (n : ℕ) : (#(early n p):ℝ) = ∑ d∈Ioc 0 p, if d∣n then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp [early]
  simp_rw [h₀]
  rw [sum_comm]
  calc
    _ ≤ ∑ d∈Ioc 0 p, ((p:ℝ)/d+1) := by
      apply sum_le_sum
      intro d hd
      rw [←sum_filter]
      simpa using multiple_count (b:=b) (p:=p) hb (mem_Ioc.mp hd).1
    _ ≤ _ := by
      simp only [div_eq_mul_inv,sum_add_distrib,←mul_sum,sum_const,Nat.card_Ioc,
        Nat.sub_zero,nsmul_eq_mul,mul_one]
      have := mul_le_mul_of_nonneg_left (A211384Vaughan.harmonic_bound hp)
        (Nat.cast_nonneg (α:=ℝ) p)
      linarith

def earlyCost (n p : ℕ) := ∏ d∈early n p, a d

theorem log_early {b p : ℕ} (hb : 0<b) (hp : 1≤p) :
    (∑ n∈Ico b (b+p), L (earlyCost n p)) ≤ p*(2+Real.log p)*L (a p) := by
  have hx : 0<a p := pos _ hp
  have hl : 0≤L (a p) := Real.log_nonneg (by exact_mod_cast hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (early_count hb hp) hl)
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  have h₀ (d : ℕ) (hd : d∈early n p) := mem_Ioc.mp (mem_filter.mp hd).1
  have h₁ : 0<earlyCost n p := prod_pos fun d hd => pos d (h₀ d hd).1
  have h₂ : earlyCost n p ≤ a p ^ #(early n p) := by
    rw [←prod_const]
    exact prod_le_prod fun d hd => increasing.monotone (h₀ d hd).2
  exact (lmono h₁ h₂).trans_eq (lpow ..)

#print axioms early_count
#print axioms log_early
end A211384Wide
