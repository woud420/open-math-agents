import A211384Track22RecoverStepLog

/-!
# Two-sided bounds on the size of the logarithmic difference
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {A B X Y F G : ℕ}

theorem logRate_bounds {y : ℝ} (hx : 0 < X) (hy : (X:ℝ) ≤ y)
    (hu : y+n ≤ (Y:ℝ)) (hf : F*n.factorial ≤ X^(n+1)) (hf' : 0 < F) :
    1/(Y:ℝ)^(n+1) ≤ logRate n y ∧ logRate n y ≤ 1/F := by
  let T := ∏ i ∈ range (n+1), (y+i)
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hy' := hx'.trans_le hy
  have ht : 0 < T := prod_pos fun i _ => by positivity
  have hh : T ≤ (Y:ℝ)^(n+1) := by
    have hw : T ≤ ∏ _ ∈ range (n+1), (Y:ℝ) := by
      apply prod_le_prod (fun i _ => by positivity)
      intro i hi
      exact (add_le_add_right (show (i:ℝ) ≤ n by
        exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)) _).trans hu
    simpa using hw
  have hi : (X:ℝ)^(n+1) ≤ T := by
    have hw : (∏ _ ∈ range (n+1), (X:ℝ)) ≤ T :=
      prod_le_prod (fun _ _ => hx'.le) (fun i _ => by
        exact hy.trans (le_add_of_nonneg_right (by positivity)))
    simpa using hw
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hg : (0:ℝ) < F := by exact_mod_cast hf'
  constructor
  · exact div_le_div₀ (by linarith) hn ht hh
  apply (div_le_div_iff₀ ht hg).mpr
  rw [one_mul,mul_comm]
  exact le_trans (by exact_mod_cast hf) hi

theorem step_log_bounds (ha : 0 < A) (hb : 0 < B) (hg : 0 < G) (hf : 2 ≤ F)
    (hl : 1/(G:ℝ) ≤ Real.log ((A:ℝ)/B))
    (hu : Real.log ((A:ℝ)/B) ≤ 1/F) :
    G*B+B ≤ G*A ∧ F*A ≤ F*B+2*B := by
  have hx : (0:ℝ) < (A:ℝ)/B := by positivity
  have h₁ := hl.trans (Real.log_le_sub_one_of_pos hx)
  have h₂ := (Real.one_sub_inv_le_log_of_pos hx).trans hu
  rw [inv_div] at h₂
  have hf' : 0 < (F:ℝ) := by exact_mod_cast (show 0 < F by omega)
  have hg' : 0 < (G:ℝ) := by exact_mod_cast hg
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  field_simp at h₁ h₂
  have hl' : A*G ≥ B*G+B := by exact_mod_cast (show (A:ℝ)*G ≥ B*G+B by linarith)
  have hu' : A*F ≤ B*F+A := by exact_mod_cast (show (A:ℝ)*F ≤ B*F+A by linarith)
  have he : A ≤ 2*B := by
    by_contra! he
    have hi := Nat.mul_le_mul_right (A-B) hf
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm F A,Nat.mul_comm F B] at hi
    omega
  rw [Nat.mul_comm G B,Nat.mul_comm G A,Nat.mul_comm F A,Nat.mul_comm F B]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logRate_bounds
#print axioms A211384Rounding.LastFall.step_log_bounds
