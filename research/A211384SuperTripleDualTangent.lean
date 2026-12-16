import A211384SuperTripleDualRecord

/-!
# A linear lower bound for growth at the doubled index

With j nonrecord jumps and b the maximum quotient, growth costs
at least b·exp(j/b). The tangent at 2/3 counts j+b/3 with a
constant larger than 1.947, independently of the maximum quotient.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

variable {b i j x y p r C : ℕ}

private theorem lower : (1947:ℝ)/1000 < Real.exp (2/3) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3) 6
  apply lt_of_lt_of_le _ h
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem linear {z : ℝ} (h : 0 ≤ z) :
    649*(3*z+1) < 1000*Real.exp z := by
  have h₀ := Real.add_one_le_exp (z-2/3)
  have h₁ := mul_lt_mul_of_pos_left lower (by linarith : 0<z-2/3+1)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (2/3)).le
  rw [← Real.exp_add,sub_add_cancel] at h₂
  linarith

private theorem geometric {m : ℝ} (hm : 1 < m) (j : ℕ) :
    Real.exp ((j:ℝ)/m) ≤ (m/(m-1))^j := by
  have h₀ : 0 < m := by linarith
  have h₁ : Real.exp (1/m) ≤ m/(m-1) := by
    have h₂ := Real.add_one_le_exp (-(1/m))
    rw [Real.exp_neg] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ h₀.le
    have h₄ : m-1 ≤ m * (Real.exp (1/m))⁻¹ := by
      apply le_trans _ h₃
      field_simp
      linarith
    rw [←div_eq_mul_inv] at h₄
    rw [le_div_iff₀ (by linarith : 0<m-1)]
    exact by simpa only [mul_comm] using (le_div_iff₀ (Real.exp_pos _)).mp h₄
  rw [show (j:ℝ)/m = j*(1/m) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h₁ j

theorem tangent (hb : 2 ≤ b) (j : ℕ) :
    649*(3*j+b)*(b-1)^j < 1000*b*b^j := by
  have hm : 1 < (b:ℝ) := by exact_mod_cast (show 1<b by omega)
  have hm' : 0 < (b:ℝ) := by linarith
  have h₀ := mul_lt_mul_of_pos_right (linear (by positivity : (0:ℝ) ≤ j/b)) hm'
  have h₁ := mul_le_mul_of_nonneg_left (geometric hm j)
    (by positivity : 0 ≤ 1000*(b:ℝ))
  have h₂ : (649:ℝ)*(3*j+b) < 1000*b*((b:ℝ)/(b-1))^j := by
    apply lt_of_lt_of_le _ h₁
    rw [mul_right_comm 1000]
    convert h₀ using 1
    field_simp
  rw [div_pow,←mul_div_assoc,lt_div_iff₀ (pow_pos (by linarith : (0:ℝ)<b-1) j)] at h₂
  have hh : (↑(b-1):ℝ) = b-1 := by rw [Nat.cast_sub (by omega : 1≤b),Nat.cast_one]
  rw [←hh] at h₂
  exact_mod_cast h₂

theorem Accum.bound (ha : Accum x y i) (hx : 0 < x) :
    1947*(i+Q 2 x/3)*a x < 1000*a (2*y) := by
  obtain ⟨b,j,hb,hj,he⟩ := ha
  have h₀ := Nat.div_mul_le_self b 3
  have h₁ : 1947*(i+Q 2 x/3) ≤ 649*(3*j+b) := by omega
  have h₂ := tangent hb j
  have h₃ := (he b le_rfl).2
  apply Nat.lt_of_mul_lt_mul_right (a:=(b-1)^j)
  calc
    _ ≤ 649*(3*j+b)*(b-1)^j*a x := by
      rw [mul_right_comm _ ((b-1)^j)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ < 1000*b*b^j*a x := Nat.mul_lt_mul_of_pos_right h₂ (apos hx)
    _ = 1000*(b*(b^j*a x)) := by ring
    _ ≤ 1000*((b-1)^j*a (2*y)) := Nat.mul_le_mul_left _ h₃
    _ = _ := by ring

theorem count_limit (hx : 0<x) (hxy : x ≤ y) (hu : y ≤ 2*x) (S : Finset ℕ)
    (hs : ∀ p∈S, x<p ∧ p≤y ∧ p.Prime ∧ 3≤p ∧ Q 2 (p-1)<Q 2 p) :
    1947*(S.card+Q 2 x/3) < 1000*Q 2 y*Q 2 x := by
  have h := (count hx hxy S hs).bound hx
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  apply lt_of_lt_of_le h
  rw [mul_assoc _ (Q 2 x),mul_Q,mul_assoc,←mul_Q 2 y]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (increasing.monotone hu))

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.count_limit
