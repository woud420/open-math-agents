import A211384Track22FiniteTieTotientTail

/-!
# A double logarithm bound for the reciprocal totient ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

def tieRho (x : ℕ) := 188 + 8*(x.log2+1).log2

theorem tie_totient_ratio (hx : 0<x) : x≤tieRho x*x.totient := by
  let U := x.log2+1
  let N := 2^44*U^2
  have hu : 0<U := Nat.succ_pos _
  have hv : (0:ℝ)<U := by positivity
  have hw : Real.log x/U ≤ 1 := by
    apply (div_le_iff₀ hv).2
    simpa [U] using tie_euler_log hx
  have hn : 1<N := Nat.lt_of_lt_of_le
    (by decide : 1<2^44) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu))
  have ho : Real.log N=44*Real.log 2+2*Real.log U := by
    dsimp only [N]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have hz : 1 ≤ 2*Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  have he := tie_euler_cut (S:=x.primeFactors) (fun p hp=>(Nat.mem_primeFactors.mp hp).1)
    hn (by linarith [tie_euler_cost hx hu])
  have hp : 2*tieEuler x.primeFactors ≤ tieRho x := by
    change 2*tieEuler x.primeFactors ≤ ((188+8*U.log2:ℕ):ℝ)
    push_cast
    linarith [tie_euler_log hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := le_trans (tie_euler_totient x) (mul_le_mul_of_nonneg_right hp (by positivity))
  exact_mod_cast hh

end A211384Rounding
#print axioms A211384Rounding.tie_totient_ratio
