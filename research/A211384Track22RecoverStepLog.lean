import A211384Track22RecoverStepPrice

/-!
# Derivative of repeated differences of the logarithm
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def logStep : ℕ → ℝ → ℝ
  | 0, x => Real.log x
  | n+1, x => logStep n x - logStep n (x+1)

noncomputable def logRate (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) / ∏ j ∈ range (n+1), (x+j)

theorem logRate_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < logRate n x := by
  unfold logRate
  exact div_pos (by exact_mod_cast Nat.factorial_pos n) (prod_pos fun i _ => by positivity)

theorem logRate_diff {x : ℝ} (hx : 0 < x) (n : ℕ) :
    logRate n x - logRate n (x+1) = logRate (n+1) x := by
  let T := ∏ j ∈ range n, (x+1+j)
  have ht : 0 < T := prod_pos fun i _ => by positivity
  have ha : (∏ j ∈ range (n+1), (x+j))=T*x := by
    rw [prod_range_succ']
    simp only [T,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)]
  have hb : (∏ j ∈ range (n+1), (x+1+j))=T*(x+1+n) := prod_range_succ _ _
  have hc : (∏ j ∈ range (n+1+1), (x+j))=T*x*(x+1+n) := by
    rw [prod_range_succ,ha,Nat.cast_succ]
    ring
  unfold logRate
  rw [ha,hb,hc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h₁ : 0 < x+1+n := by positivity
  field_simp
  ring

theorem logStep_has {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (logStep n) (logRate n x) x := by
  induction n generalizing x with
  | zero =>
    have he : logRate 0 x = x⁻¹ := by simp [logRate]
    rw [he]
    exact Real.hasDerivAt_log hx.ne'
  | succ n ih =>
    rw [←logRate_diff hx]
    exact (ih hx).sub ((ih (show 0 < x+1 by positivity)).comp_add_const x 1)

theorem logStep_mean {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ y ∈ Set.Ioo x (x+1), logStep (n+1) x = -logRate n y := by
  have hh := exists_hasDerivAt_eq_slope (logStep n) (logRate n)
    (show x < x+1 by linarith) (fun y hy =>
      (logStep_has (hx.trans_le hy.1) n).continuousAt.continuousWithinAt)
    (fun y hy => logStep_has (hx.trans hy.1) n)
  obtain ⟨y,hy,h⟩ := hh
  rw [show x+1-x=1 by ring,div_one] at h
  exact ⟨y,hy,by rw [logStep,h];ring⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logRate_pos
#print axioms A211384Rounding.LastFall.logRate_diff
#print axioms A211384Rounding.LastFall.logStep_has
#print axioms A211384Rounding.LastFall.logStep_mean
