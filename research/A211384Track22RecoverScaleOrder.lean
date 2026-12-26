import A211384Track22RecoverScaleRound

/-!
# Ordering the two kinds of steps to keep all partial scales between one and six
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Real
variable {E F : ℕ} {μ : ℝ}

theorem scale_prev (he : 2 ≤ E) (hf : 2 ≤ F) (hh : E*F=6)
    (hl : 1 ≤ μ) (hu : μ ≤ 6) (ht : log μ = i*log E-j*log F)
    (h : 0 < i+j) :
    (∃ ν : ℝ, 1 ≤ ν ∧ ν ≤ 6 ∧ μ = ν*E ∧ 0 < i ∧
      log ν = ((i-1:ℕ):ℝ)*log E-j*log F) ∨
    (1 ≤ μ*F ∧ μ*F ≤ 6 ∧ 0 < j ∧ log (μ*F) = i*log E-((j-1:ℕ):ℝ)*log F) := by
  have ha : 1 < (E:ℝ) := by exact_mod_cast he
  have hb : 1 < (F:ℝ) := by exact_mod_cast hf
  have hp : 0 < (E:ℝ) := by linarith
  have hq : 0 < (F:ℝ) := by linarith
  have hx : 0 < μ := by linarith
  by_cases hs : E ≤ μ
  · have hi : 0 < i := by
      by_contra! hh'
      have ht' := log_pos (ha.trans_le hs)
      rw [show i=0 by omega,Nat.cast_zero,zero_mul] at ht
      linarith [mul_nonneg (Nat.cast_nonneg j (α:=ℝ)) (log_pos hb).le]
    left
    refine ⟨μ/E,(one_le_div hp).mpr hs,(div_le_self hx.le ha.le).trans hu,
      (div_mul_cancel₀ _ hp.ne').symm,hi,?_⟩
    rw [log_div hx.ne' hp.ne',ht,Nat.cast_sub hi,Nat.cast_one]
    ring
  have hj : 0 < j := by
    by_contra! hh'
    rw [show j=0 by omega,Nat.cast_zero,zero_mul,sub_zero] at ht
    have ht' := log_lt_log hx (lt_of_not_ge hs)
    have hi : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    linarith [le_mul_of_one_le_left (log_pos ha).le hi]
  have hm : μ*F ≤ 6 := (mul_le_mul_of_nonneg_right (lt_of_not_ge hs).le hq.le).trans_eq
    (by exact_mod_cast hh)
  right
  refine ⟨one_le_mul_of_one_le_of_one_le hl hb.le,hm,hj,?_⟩
  rw [log_mul hx.ne' hq.ne',ht,Nat.cast_sub hj,Nat.cast_one]
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_prev
