import A211384Track22FiniteSpanGridMertens

/-!
# Only a triple logarithm in the reciprocal totient estimate
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

def spanGridRatio (z : Nat) := 228 + 16*(spanGridDepth z).log2

theorem span_grid_ratio (hd : x∣z) (hz : 0<z)
    (hc : (x.primeFactors.filter (fun r=>2<r ∧ r≤(z.log2+1)^2)).card<spanGridDepth z) :
    x≤spanGridRatio z*x.totient := by
  let U := spanGridDepth z
  let N := 2^52*U^4
  have hu : 2≤U := by unfold U spanGridDepth;omega
  have hu' : 0<U := by omega
  have hv : (0:ℝ)<U := by positivity
  have hn : 1<N := Nat.lt_of_lt_of_le
    (by decide : 1<2^52) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu'))
  have ho : Real.log N=52*Real.log 2+4*Real.log U := by
    dsimp only [N]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have hw : 1 ≤ 2*Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  have he := tie_euler_cut (S:=x.primeFactors) (fun p hp=>(Nat.mem_primeFactors.mp hp).1)
    hn (by linarith [span_grid_mertens hd hz hu hc])
  have hp : 2*tieEuler x.primeFactors ≤ spanGridRatio z := by
    change 2*tieEuler x.primeFactors ≤ ((228+16*U.log2:ℕ):ℝ)
    push_cast
    linarith [tie_euler_log hu', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := le_trans (tie_euler_totient x) (mul_le_mul_of_nonneg_right hp (by positivity))
  exact_mod_cast hh

theorem Peak.span_grid_ratio (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : spanGridStart z≤q) (hx : x∣z) :
    x≤spanGridRatio z*x.totient :=
  A211384Rounding.span_grid_ratio hx (by omega) (h.span_grid_sparse hz hs hf hh hd hq hx)

end A211384Rounding
#print axioms A211384Rounding.span_grid_ratio
#print axioms A211384Rounding.Peak.span_grid_ratio
