import A211384Track22RecoverLogBlock

/-!
# A choice of multiplicities making all the weighted integrals nonnegative
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

def logExp (n : ℕ) (U : ℕ → ℤ) (i : ℕ) := n + if U i < 0 then 1 else 0

theorem logExp_bounds (hn : 0 < n) (U : ℕ → ℤ) (i : ℕ) :
    n ≤ logExp n U i ∧ logExp n U i ≤ 2*n := by
  unfold logExp
  split <;> omega

noncomputable def logValue (b i : ℕ) (x : ℝ) : ℝ :=
  (x-(b+i:ℕ))*(x-((b+i+1:ℕ):ℝ))

variable {U : ℕ → ℤ} {u : ℝ}

theorem logBlock_eval (b : ℕ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    (logBlock b e m).eval₂ (Int.castRingHom ℝ) x =
      ∏ i ∈ range m, logValue b i x ^ e i := by
  change (eval₂RingHom (Int.castRingHom ℝ) x) _ = _
  rw [logBlock,map_prod]
  refine prod_congr rfl fun i _ => ?_
  change eval₂ _ _ _ = _
  rw [eval₂_pow,logPair,eval₂_mul,eval₂_sub,eval₂_sub,eval₂_X,eval₂_C,eval₂_C]
  simp [logValue]

theorem logValue_sign (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ))
    (hi : i ≠ j) : 0 ≤ logValue b i u := by
  rcases lt_or_gt_of_ne hi with h|h
  · have ht : ((b+i+1:ℕ):ℝ) ≤ ((b+j:ℕ):ℝ) := by exact_mod_cast (by omega : b+i+1 ≤ b+j)
    have h' := ht.trans hu.1.le
    exact mul_nonneg (sub_nonneg.mpr (by push_cast at *;linarith)) (sub_nonneg.mpr h')
  have ht : ((b+j+1:ℕ):ℝ) ≤ ((b+i:ℕ):ℝ) := by exact_mod_cast (by omega : b+j+1 ≤ b+i)
  have h' := hu.2.le.trans ht
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (by
    push_cast at *;linarith))

theorem logBlock_sign (hn : Even n) (hj : j < 32)
    (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ)) :
    0 ≤ (U j:ℝ)*(logBlock b (logExp n U) 32).eval₂ (Int.castRingHom ℝ) u := by
  rw [logBlock_eval,←mul_prod_erase _ _ (mem_range.mpr hj),←mul_assoc]
  refine mul_nonneg ?_ (prod_nonneg fun i hi =>
    pow_nonneg (logValue_sign hu (mem_erase.mp hi).1) _)
  rw [logExp]
  split
  next h =>
    have hv : logValue b j u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1.le) (sub_nonpos.mpr hu.2.le)
    rw [pow_succ]
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast h.le)
      (mul_nonpos_of_nonneg_of_nonpos (hn.pow_nonneg _) hv)
  next h =>
    exact mul_nonneg (by exact_mod_cast le_of_not_gt h) (hn.pow_nonneg _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logExp_bounds
#print axioms A211384Rounding.LastFall.logBlock_eval
#print axioms A211384Rounding.LastFall.logValue_sign
#print axioms A211384Rounding.LastFall.logBlock_sign
